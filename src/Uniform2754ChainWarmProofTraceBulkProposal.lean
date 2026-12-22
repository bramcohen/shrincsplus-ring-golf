import Uniform2754ChainWarmProofTraceBulkGross
import Uniform2754ChainWarmProofTraceBulkLedger
import Uniform2754ChainWarmProofTraceStreamFast
import Uniform2754WarmNumerals

namespace WarmCore.Intake.Light.Bulk
open Lean Elab Term Token
set_option exponentiation.threshold 65536

def fromBook (xs : Array (Array Nat)) : Book := fun d n =>
  let row := xs[d]?.getD #[]
  (row[2*n]?.getD 0,row[2*n+1]?.getD 0)

/-- Untrusted packed debt coefficients. Each tier is checked by tierOK. -/
elab "warmBook% " u:num b:num : term => do
  let v := if b.getNat = 7 then Cube16B7.data else
    if u.getNat = 16 then Cube16B1.data else
    if u.getNat = 32 then Cube32B1.data else Cube64B1.data
  let nat := Lean.mkConst ``Nat
  let mut rows := #[]
  for d in [:29] do
    let mut values := #[]
    for n in [:min (d+1) 26] do
      values := values.push (mkRawNatLit (table large v (d-n) n))
      values := values.push (mkRawNatLit (table 1 v (d-n) n))
    rows := rows.push (← Meta.mkArrayLit nat values.toList)
  let arr ← Meta.mkArrayLit (mkApp (Lean.mkConst ``Array [.zero]) nat) rows.toList
  return mkApp (Lean.mkConst ``fromBook) arr

/-- Evaluate all debt proposals together to share the two matrix products.
The downstream equality checks the entire resulting list. -/
elab "warmSpent% " size:num f:term : term => do
  let nat := Lean.mkConst ``Nat
  let fn ← elabTermEnsuringType f (some (← mkArrow nat nat))
  synthesizeSyntheticMVarsNoPostponing
  let fn ← instantiateMVars fn
  if fn.hasFVar || fn.hasMVar then throwError "expected a closed debt function"
  let expr := mkApp3 (Lean.mkConst ``word) (mkRawNatLit large) fn (mkRawNatLit size.getNat)
  let .ok (.lit (.natVal x)) := Kernel.whnf (← getEnv) {} (mkApp2 (Lean.mkConst ``Nat.add) expr (mkRawNatLit 0))
    | throwError "cannot reduce the packed debt proposal"
  Meta.mkListLit nat ((List.range size.getNat).map fun j => mkRawNatLit (Bits.part 1024 x j))

end WarmCore.Intake.Light.Bulk

namespace WarmCore.Intake.Light.Bulk
open Lean Elab Term WarmCore.Intake.Light.Stream.Proposal
set_option exponentiation.threshold 65536

/-- Proposed gross amounts are checked together by compareGross, including
the second arm of a row where its last entry is ineligible. -/
elab "warmGross% " q:num late:num lost:num bank:ident : term => do
  let info ← getConstInfo (← resolveGlobalConstNoOverload bank)
  let some grid := info.value? | throwError "missing bank proposal"
  let r := fromData q.getNat (memo q.getNat (retrieve (oldGrid grid)))
  let q := q.getNat
  let tier := ((List.range 10).map fun l =>
    (words q r (fun j => keep j late.getNat) l,
      if lost.getNat = 0 then 0 else words q r (fun _ x => x) l)).toArray
  let amounts := (List.range (q+1)).map fun k => Id.run do
    let mut total := 0
    for l in [k:min 10 (q+1)] do
      let (paid,all) := tier[l]!
      let live := digitAt paid k + if k=l then 0 else digitAt paid (l+1+k)
      total := total + if lost.getNat = 0 then live else
        digitAt all k + digitAt all (l+1+k) - live
    return mkRawNatLit total
  Meta.mkListLit (Lean.mkConst ``Nat) amounts

end WarmCore.Intake.Light.Bulk
