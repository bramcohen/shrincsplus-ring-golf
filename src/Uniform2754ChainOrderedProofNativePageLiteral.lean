import Uniform2754ChainOrderedProofNativeRateBook
open Lean Elab Term in
/-- Propose an integer literal. Every consumer rechecks the result by kernel reduction. -/
elab "pageLiteral " e:term:arg : term => do
  let x ← elabTermEnsuringType e (mkConst ``Nat)
  synthesizeSyntheticMVarsNoPostponing
  let x ← instantiateMVars x
  let .ok y := Lean.Kernel.whnf (←getEnv) {} x | throwError "terminal integer reduction failed"
  if y.isConstOf ``Nat.zero then return mkNatLit 0
  let some z := y.rawNatLit? | throwError "terminal expression did not reduce to a numeral"
  return mkNatLit z

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo
open scoped Classical
noncomputable section
set_option maxHeartbeats 300000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 20000000
set_option Elab.async false

def index (j : ℕ) : Window :=
  ⟨j%32,j/32%32,j/1024%32,j/32768%32,j/1048576%3,j/3145728%3,j/9437184%3⟩
def digit (w v j : ℕ) := (v >>> (w*j)) % (1 <<< w)
def point (codes j : ℕ) := digit 26 codes j / 2
def pendingAt (codes j : ℕ) := decide (digit 26 codes j % 2 = 1)

def block (S : Sheet) (pool : Bool) (codes m : ℕ) :=
  (List.range m).foldr (fun j v =>
    let i := pendingAt codes j
    let w := index (point codes j)
    (if pool then S.other i w.k w.x else S.kept i w) + (v <<< 2048)) 0

def fineRows (codes m v : ℕ) : List (Bool × Window × ℕ) :=
  (List.range m).map fun j => (pendingAt codes j,index (point codes j),digit 2048 v j)
def poolRows (codes m v : ℕ) : List (Bool × ℕ × ℕ × ℕ) :=
  (List.range m).map fun j =>
    let w := index (point codes j)
    (pendingAt codes j,w.k,w.x,digit 2048 v j)
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo
