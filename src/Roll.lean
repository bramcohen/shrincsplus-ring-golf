import Advance
import Truncate
namespace Short2755.Primary.Trio.Track
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
attribute [local irreducible] edge Joint.read wire lowPos lastBit

def strip (v x : Path) (limit : ℕ) : Tape :=
  fun n => if n<limit ∧ touch (edge v n) (edge x n) then some (edge v n) else none

def roll (v x : Path) (limit : ℕ) (prev : Option ℕ) (m : ℕ) : ℕ → ℚ
  | 0 => 1
  | k+1 =>
    if m<limit ∧ touch (edge v m) (edge x m) then
      localCost v x prev m * (boost v x m * roll v x limit (some m) (m+1) k)
    else roll v x limit prev (m+1) k

def rawCost (f : Prop) : List Mark → ℚ
  | [] => 1
  | a::l => (if f then a.firstRate else a.rate) * volume l

theorem allOrdinary (f : Prop) (hf : ¬f) (l : List Mark) : rawCost f l = volume l := by
  cases l with
  | nil => rfl
  | cons a l => rw [rawCost,if_neg hf]; rfl

theorem volumeNN (l : List Mark) : 0 ≤ volume l := by
  induction l with
  | nil => exact zero_le_one
  | cons a l ih =>
    change 0 ≤ a.rate * volume l
    exact mul_nonneg (by unfold Mark.rate; positivity) ih

theorem rollBound (v x : Path) (limit k m j : ℕ) (prev : Option ℕ) (win : m+k≤44)
    (history : m<limit → beforeMark v x prev m j) :
    rawCost (fresh v x prev) (scan (strip v x limit) m j k).marks ≤
      prepaid v x prev * roll v x limit prev m k := by
  induction k generalizing m j prev with
  | zero =>
    simp only [scan,rawCost,roll,mul_one]
    cases prev with
    | none => exact le_rfl
    | some n => exact boostNN v x n
  | succ k ih =>
    by_cases e : m<limit ∧ touch (edge v m) (edge x m)
    · have t : strip v x limit m = some (edge v m) := if_pos e
      simp only [scan,t,rawCost,roll,if_pos e]
      have a := advanced v x prev m j (by omega) (history e.1) e.2
      have b := ih (m+1) 0 (some m) (by omega) (fun _ => ⟨rfl,e.2,fun _ _ _ => by omega⟩)
      rw [allOrdinary _ (by intro r; cases r.1),prepaid] at b
      have nonneg : 0 ≤ prepaid v x prev * localCost v x prev m := by
        apply le_trans _ a
        split <;> simp only [Mark.firstRate,Mark.rate] <;> positivity
      rw [←mul_assoc (prepaid v x prev)]
      exact mul_le_mul a b (volumeNN _) nonneg
    · have t : strip v x limit m = none := if_neg e
      simp only [scan,t,roll,if_neg e]
      apply ih _ _ _ (by omega)
      intro a
      exact noMark v x _ _ _ (history (by omega)) (fun c => e ⟨by omega,c⟩)

#print axioms rollBound
end
end Short2755.Primary.Trio.Track
