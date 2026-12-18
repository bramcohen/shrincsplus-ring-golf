import Uniform2754ChainWarmProofTraceLagCache
namespace WarmCore.Intake.Light.Lag
open Lean Stream.Proposal

def combine (w0 w1 w2 : Nat) (W0 W1 W2 : Occupancy) : Occupancy :=
  fun k i g c F G C =>
    w0 * W0 k i g c F G C + w1 * W1 k i g c F G C + w2 * W2 k i g c F G C

def compact (k : Nat) (L : List (Nat × Nat)) :=
  L.flatMap fun z => (List.range z.1).map fun i => decode k ((z.2 >>> (i*320)) % 2^320)

def compress (L : List (Point × Nat)) : List (Nat × Nat) :=
  let encode (p : Point × Nat) := p.1.i + p.1.g*32 + p.1.c*1024 +
    p.1.F*32768 + p.1.G*65536 + p.1.C*131072 + p.2*262144
  (List.range ((L.length+31)/32)).map fun i =>
    let items := ((L.drop (32*i)).take 32)
    (items.length, items.foldr (fun x n => encode x + (n <<< 320)) 0)

def fromPrior (q late : Nat) (prev : Name) : MetaM Occupancy := do
  let info ← getConstInfo prev
  let some grid := info.value? | throwError "missing predecessor proposal"
  let cells := memo q (retrieve (oldGrid grid))
  return clip late (fromData q cells)

elab "warmTri " q:num k:num w0:num t0:num p0:ident w1:num t1:num p1:ident
    w2:num t2:num p2:ident : term => do
  let W0 ← fromPrior q.getNat t0.getNat (← resolveGlobalConstNoOverload p0)
  let W1 ← fromPrior q.getNat t1.getNat (← resolveGlobalConstNoOverload p1)
  let W2 ← fromPrior q.getNat t2.getNat (← resolveGlobalConstNoOverload p2)
  let W := combine w0.getNat w1.getNat w2.getNat W0 W1 W2
  let rows := compress (cohort q.getNat k.getNat W)
  let elem := mkApp2 (mkConst ``Prod [.zero,.zero]) (mkConst ``Nat) (mkConst ``Nat)
  let entries ← rows.mapM fun v => Meta.mkAppM ``Prod.mk #[mkNatLit v.1,mkNatLit v.2]
  return mkApp2 (mkConst ``compact) (mkNatLit k.getNat) (← Meta.mkListLit elem entries)
