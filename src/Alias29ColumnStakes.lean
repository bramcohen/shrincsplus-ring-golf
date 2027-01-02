import Alias29ColumnPosterior
import Alias29ColumnDice
import Alias29ColumnRebate
import Alias29ColumnBranching
namespace Alias29.Shortage.Replay
open ShrincsGolf Alias29.Images OracleComp OracleSpec OracleComp.EvalDist
open Short2755.Primary.RootGame.Alias29.External Short2755.Primary.RootGame.Alias29.Column
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open Final Alias29.Contest
open _root_.Alias29.Digest (Answer)
open scoped Classical ENNReal
noncomputable section
set_option exponentiation.threshold 10000
attribute [local irreducible] siteBook book tr FieldTree.Sr.htShape Tree.topLeaves msg frame
set_option maxHeartbeats 150000
set_option maxRecDepth 1800
section
variable {D : Finset Query} (sites : siteBook ⊆ D) (roots : book ⊆ D) (cb : Callback)
variable (dec : Snapshot D → BitVec 256 → Option Answer)

theorem posteriorEV (f : Snapshot D → ℝ≥0∞) :
    expectedValue (poolKeys sites roots cb) f =
    expectedValue (poolKeys sites roots cb) (fun x =>
      expectedValue (SF (dec x)) (fun fib => expectedValue (ST (dec x)) (fun T => f (renewed x fib T)))) := by
  have e := sameEV (posterior sites roots cb (fun x => (pure x : ProbComp (Snapshot D))) dec) f
  simpa only [expectedValue_bind,expectedValue_pure,bind_pure] using e

#print axioms posteriorEV
end

section
section
section
section
variable {D : Finset Query} (sites : siteBook ⊆ D) (roots : book ⊆ D) (cb : Callback)
variable (dec : Snapshot D → BitVec 256 → Option Answer)

variable (a : Player) (Q : Nat) (x : Snapshot D) (fib : FibTab) (T : DigTab)
def liveHash (v : Sites → Ans) (y : Ans) :=
  mergeH (table ((search (factory sites roots cb)).patched x.1 v y)) fib T

attribute [local irreducible] mergeH table search factory renewed routed withKey dice
theorem routeAt (p : Search D) (sk : SecretKey) (t : D → Ans) (v : Sites → Ans) (y : Ans)
    (h : Hash) (e : table (p.patched (sk,t) v y) = h) :
    ENNReal.ofReal (routed (machinePrograms candidate) a Q D p.order (sk,t) v y : ℝ) =
    expectedValue (dice a sk) (fun tp => ind (succeeds a sk Q h tp)) := by
  subst h
  unfold routed table Search.patched
  exact diceEV a sk Q _
#print axioms routeAt
end

variable {D : Finset Query} (sites : siteBook ⊆ D) (roots : book ⊆ D) (cb : Callback)
variable (dec : Snapshot D → BitVec 256 → Option Answer)

variable (a : Player) (Q : Nat) (x : Snapshot D) (fib : FibTab) (T : DigTab)
variable (p : Search D) (loss : Pay D) (pos : ∀ z v y, 0 ≤ loss z v y)
def weight (z : Seed D) (h : Hash) (v : Sites → Ans) (y : Ans) (tp : Coins) :=
  ind (succeeds a z.1 Q h tp) * rebate (loss z v y)
attribute [local irreducible] dice routed withKey table
include pos in
theorem weight_le (z : Seed D) (h : Hash) (v : Sites → Ans) (y : Ans)
    (e : table (p.patched z v y) = h) :
    ENNReal.ofReal (remaining (machinePrograms candidate) a Q D p.order loss z v y : ℝ) ≤
    expectedValue (dice a z.1) (weight a Q loss z h v y) := by
  rcases z with ⟨sk,t⟩
  refine discounted _ (fun tp => ind (succeeds a sk Q h tp)) _ _
    ?_ ?_ (pos _ _ _) (routeAt a Q p sk t v y h e)
  · unfold routed withKey
    exact (chance_ok _ _).1
  · unfold routed withKey
    exact (chance_ok _ _).2.1
#print axioms weight_le
end

variable {D : Finset Query} (sites : siteBook ⊆ D) (roots : book ⊆ D) (cb : Callback)
variable (dec : Snapshot D → BitVec 256 → Option Answer)

variable (a : Player) (Q : Nat) (x : Snapshot D) (fib : FibTab) (T : DigTab)
variable (loss : Pay D) (pos : ∀ z v y, 0 ≤ loss z v y)
def optionPay (f : (Sites → Ans) → Ans → Coins → ℝ≥0∞) (o : Option Entry) (tp : Coins) :=
  match o with
  | none => (0:ℝ≥0∞)
  | some (v,y) => f v y tp
theorem optionPay_le (d : ProbComp Coins) (r : (Sites → Ans) → Ans → ℚ)
    (f : (Sites → Ans) → Ans → Coins → ℝ≥0∞) (o : Option Entry)
    (h : ∀ v y, ENNReal.ofReal (r v y : ℝ) ≤ expectedValue d (f v y)) :
    rawFee r o ≤ expectedValue d (optionPay f o) := by
  cases o with
  | none => exact bot_le
  | some pair => exact h pair.1 pair.2

def expenseAt (z : Seed D) (h : (Sites → Ans) → Ans → Hash) (o : Option Entry) :=
  optionPay (fun v y => weight a Q loss z (h v y) v y) o
attribute [local irreducible] dice table weight routed
include pos in
theorem at_le (p : Search D) (z : Seed D) (h : (Sites → Ans) → Ans → Hash) (o : Option Entry)
    (e : ∀ v y, table (p.patched z v y) = h v y) :
    rawFee (remaining (machinePrograms candidate) a Q D p.order loss z) o ≤
    expectedValue (dice a z.1) (expenseAt a Q loss z h o) := by
  exact optionPay_le (dice a z.1) _ (fun v y => weight a Q loss z (h v y) v y) o
    (fun v y => weight_le a Q p loss pos z (h v y) v y (e v y))
#print axioms at_le
end

variable {D : Finset Query} (sites : siteBook ⊆ D) (roots : book ⊆ D) (cb : Callback)
variable (dec : Snapshot D → BitVec 256 → Option Answer)

variable (a : Player) (Q : Nat) (x : Snapshot D) (fib : FibTab) (T : DigTab)
variable (loss : Pay D) (pos : ∀ z v y, 0 ≤ loss z v y)
def expense :=
  expenseAt a Q loss (renewed x fib T).1 (liveHash sites roots cb x fib T) x.2.2

#check expense
#check liveHash
#check expenseAt
#check patchedHash
end

section
section
variable {D : Finset Query} (sites : siteBook ⊆ D) (roots : book ⊆ D) (cb : Callback)
variable (dec : Snapshot D → BitVec 256 → Option Answer)

variable (a : Player) (Q : Nat) (x : Snapshot D) (fib : FibTab) (T : DigTab)
variable (loss : Pay D) (pos : ∀ z v y, 0 ≤ loss z v y)
attribute [local irreducible] table weave mergeH
theorem renewedTail (sk : SecretKey) (u : D → Ans) (c : Cell) (o : Option Entry) :
    (renewed ((sk,u),c,o) fib T).2.2 = o := by
  unfold renewed restamp
  rfl
theorem renewedKey (sk : SecretKey) (u : D → Ans) (c : Cell) (o : Option Entry) :
    (renewed ((sk,u),c,o) fib T).1.1 = sk := by
  unfold renewed restamp reset
  rfl
#print axioms renewedTail
#print axioms renewedKey
end

variable {D : Finset Query} (sites : siteBook ⊆ D) (roots : book ⊆ D) (cb : Callback)
variable (dec : Snapshot D → BitVec 256 → Option Answer)

variable (a : Player) (Q : Nat) (x : Snapshot D) (fib : FibTab) (T : DigTab)
variable (loss : Pay D) (pos : ∀ z v y, 0 ≤ loss z v y)
attribute [local irreducible] renewed search factory dice table rawFee expenseAt remaining mergeH Search.patched
theorem matched (complete : Extends D) (v : Sites → Ans) (y : Ans) :
    table ((search (factory sites roots cb)).patched (renewed x fib T).1 v y) =
      liveHash sites roots cb x fib T v y := by
  unfold liveHash
  exact patchedHash sites roots cb complete x fib T v y
#print axioms matched
end

section
variable {D : Finset Query} (sites : siteBook ⊆ D) (roots : book ⊆ D) (cb : Callback)
variable (dec : Snapshot D → BitVec 256 → Option Answer)

variable (a : Player) (Q : Nat) (x : Snapshot D) (fib : FibTab) (T : DigTab)
variable (loss : Pay D) (pos : ∀ z v y, 0 ≤ loss z v y)
attribute [local irreducible] renewed liveHash search factory dice table rawFee expenseAt remaining
include pos in
theorem due_le (complete : Extends D) :
    let p := search (factory sites roots cb)
    due (remaining (machinePrograms candidate) a Q D p.order loss) (renewed x fib T) ≤
    expectedValue (dice a x.1.1) (expense sites roots cb a Q x fib T loss) := by
  intro p
  unfold due expense
  obtain ⟨⟨sk,u⟩,c,o⟩ := x
  simp only [renewedTail,renewedKey]
  have g := at_le a Q loss pos p (renewed ((sk,u),c,o) fib T).1 (liveHash sites roots cb ((sk,u),c,o) fib T) o
    (matched sites roots cb ((sk,u),c,o) fib T complete)
  rw [renewedKey] at g
  exact g
#print axioms due_le
end

variable {D : Finset Query} (sites : siteBook ⊆ D) (roots : book ⊆ D) (cb : Callback)
variable (dec : Snapshot D → BitVec 256 → Option Answer)

variable (a : Player) (Q : Nat) (loss : Pay D) (pos : ∀ z v y, 0 ≤ loss z v y)
abbrev Side := FibTab × Coins
def sideDraw (x : Snapshot D) : ProbComp Side :=
  SF (dec x) >>= fun fib => dice a x.1.1 >>= fun tp => pure (fib,tp)
def stake (x : Snapshot D × Side) :=
  expectedValue (ST (dec x.1)) fun T => expense sites roots cb a Q x.1 x.2.1 T loss x.2.2

attribute [local irreducible] dice SF poolKeys expense search factory
include pos in
theorem stakes (complete : Extends D) :
    let p := search (factory sites roots cb)
    expectedValue (poolKeys sites roots cb)
        (due (remaining (machinePrograms candidate) a Q D p.order loss)) ≤
      expectedValue (extended sites roots cb (sideDraw dec a)) (stake sites roots cb dec a Q loss) := by
  intro p
  rw [posteriorEV sites roots cb dec]
  simp only [extended,sideDraw,stake,expectedValue_bind,expectedValue_pure]
  apply expectedValue_mono
  intro x
  apply expectedValue_mono
  intro fib
  rw [swapEV (dice a x.1.1) (ST (dec x))]
  apply expectedValue_mono
  intro T
  exact due_le sites roots cb a Q x fib T loss pos complete
#print axioms stakes
end
end Alias29.Shortage.Replay
