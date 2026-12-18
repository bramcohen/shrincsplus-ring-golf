import Uniform2754ChainWarmProofTraceLagChannels
import Uniform2754ChainWarmProofTraceStreamFast
namespace WarmCore.Intake.Light.Lag

def decode (k v : Nat) : Point × Nat :=
  (⟨k, v%32, (v/32)%32, (v/1024)%32, (v/32768)%2, (v/65536)%2, (v/131072)%2⟩,v/262144)

def chunk (k n : Nat) (word : Nat) : List (Point × Nat) :=
  (List.range n).map fun i => decode k ((word >>> (i*192)) % 2^192)

def snapshot (k : Nat) (L : List (Nat × Nat)) :=
  L.flatMap fun z => chunk k z.1 z.2

open Lean Stream.Proposal

/-- Compacting proposals are untrusted. A separate kernel proof compares the
    whole ordered list, including the omission of zero-mass states. -/
def chunks (L : List (Point × Nat)) : List (Nat × Nat) :=
  let encode (p : Point × Nat) := p.1.i + p.1.g*32 + p.1.c*1024 +
    p.1.F*32768 + p.1.G*65536 + p.1.C*131072 + p.2*262144
  (List.range ((L.length+31)/32)).map fun i =>
    let items := ((L.drop (32*i)).take 32)
    (items.length, items.foldr (fun x n => encode x + (n <<< 192)) 0)

elab "warmSnapshot " q:num k:num late:num prev:ident : term => do
  let info ← getConstInfo (← resolveGlobalConstNoOverload prev)
  let some grid := info.value? | throwError "missing predecessor proposal"
  let cells := memo q.getNat (retrieve (oldGrid grid))
  let W := clip late.getNat (fromData q.getNat cells)
  let rows := chunks (cohort q.getNat k.getNat W)
  let elem := mkApp2 (mkConst ``Prod [.zero,.zero]) (mkConst ``Nat) (mkConst ``Nat)
  let entries ← rows.mapM fun v => Meta.mkAppM ``Prod.mk #[mkNatLit v.1,mkNatLit v.2]
  return mkApp2 (mkConst ``snapshot) (mkNatLit k.getNat) (← Meta.mkListLit elem entries)
