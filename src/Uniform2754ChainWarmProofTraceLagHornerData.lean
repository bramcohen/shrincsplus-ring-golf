import Uniform2754ChainWarmProofTraceLagHorner
namespace WarmCore.Intake.Light.Lag.Horner
open Lean Stream.Proposal

def partOf {α : Type} (mark : Nat) (p : α × α) := if mark=0 then p.1 else p.2

def restore (D : Deck) : Occupancy :=
  fun _ i g c F G C =>
    let L := partOf F (D.getD (i-F) ([],[]))
    let z := partOf G (L.getD (g-G) (0,0))
    (z >>> (field*(2*(c-C)+C))) % (1 <<< field)

def flat (q i F g G : Nat) := 2*((2*i+F)*(q+1)+g)+G

def group (q : Nat) (states : List (Point × Nat)) : Deck := Id.run do
  let mut counts := Array.replicate (4*(q+1)*(q+1)) 0
  let mut sizes := Array.replicate (2*(q+1)) 0
  let mut top := 0
  for (s,m) in states do
    let j := s.i-s.F
    let h := s.g-s.G
    let ix := flat q j s.F h s.G
    counts := counts.set! ix (counts[ix]! + (m <<< (field*(2*(s.c-s.C)+s.C))))
    sizes := sizes.set! (2*j+s.F) (max sizes[2*j+s.F]! (h+1))
    top := max top (j+1)
  let lines := fun j F => (List.range sizes[2*j+F]!).map fun g =>
    (counts[flat q j F g 0]!, counts[flat q j F g 1]!)
  return (List.range top).map fun i => (lines i 0,lines i 1)

def untrusted (q k mode : Nat) (prev : Name) : MetaM Deck := do
  let info ← getConstInfo prev
  let some grid := info.value? | throwError "missing compact proposal"
  let number := fun (e : Expr) =>
    (if e.isAppOfArity ``OfNat.ofNat 3 then e.appFn!.appArg! else e).rawNatLit?.getD 0
  let pairs : List (Nat × Nat) := (listData grid.appArg!).map fun v =>
    (number v.appFn!.appArg!,number v.appArg!)
  let rows := if mode=0 then snapshot k pairs else compact k pairs
  return group q rows

def proposedDeck (D : Deck) : MetaM Expr := do
  let n := mkConst ``Nat
  let pp := mkApp2 (mkConst ``Prod [.zero,.zero]) n n
  let line := listType pp
  let pair := mkApp2 (mkConst ``Prod [.zero,.zero]) line line
  let encoded := fun (L : Lines) => do
    let terms ← L.mapM fun v => Meta.mkAppM ``Prod.mk #[mkNatLit v.1,mkNatLit v.2]
    Meta.mkListLit pp terms
  let terms ← D.mapM fun p => do
    Meta.mkAppM ``Prod.mk #[←encoded p.1,←encoded p.2]
  Meta.mkListLit pair terms

elab "warmDeck " q:num k:num mode:num prev:ident : term => do
  let D ← untrusted q.getNat k.getNat mode.getNat (←resolveGlobalConstNoOverload prev)
  proposedDeck D

elab "warmRows " q:num k:num mode:num limit:num rich:num y:num prev:ident : term => do
  let D ← untrusted q.getNat k.getNat mode.getNat (←resolveGlobalConstNoOverload prev)
  let rows := firstStage q.getNat limit.getNat (rich.getNat != 0) y.getNat (q.getNat-k.getNat) D
  let n := mkConst ``Nat
  let terms ← rows.mapM fun row => Meta.mkListLit n (row.map mkNatLit)
  Meta.mkListLit (listType n) terms
