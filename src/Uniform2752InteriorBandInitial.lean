import Uniform2752InteriorBandFlag

/-! The evaluator zips the initial count weights with the marked
component. Expand this dot product over the concrete entry indices. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
open Uniform2752InteriorBandValue Uniform2752InteriorBandTargets
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

def dot (i : List ℕ) (v : QVec) : ℚ :=
  (i.zip v).foldl (fun s p => s + (p.1:ℚ)*p.2.2) 0

theorem dot_cons (a : ℕ) (p : ℚ × ℚ) (i : List ℕ) (v : QVec) :
    dot (a::i) (p::v) = a*p.2 + dot i v := by
  let step : ℚ → ℕ × (ℚ × ℚ) → ℚ := fun s x => s + x.1*x.2.2
  have shift (l : List (ℕ × (ℚ × ℚ))) (s t : ℚ) :
      l.foldl step (s+t) = s + l.foldl step t := by
    induction l generalizing t with
    | nil => rfl
    | cons x xs ih =>
      rw [List.foldl_cons,List.foldl_cons,← ih]
      simp only [step,add_assoc]
  change (i.zip v).foldl step (0+a*p.2) = a*p.2 + (i.zip v).foldl step 0
  rw [← shift,add_comm]

theorem dot_sum (i : List ℕ) (v : QVec) :
    dot i v = ∑ c ∈ range i.length, (i.getD c 0 : ℚ) * (qat v c).2 := by
  induction i generalizing v with
  | nil => simp [dot]
  | cons a i ih =>
    rw [List.length_cons,sum_range_succ']
    cases v with
    | nil => simp [dot,qat,List.getD]
    | cons p v =>
      rw [dot_cons,ih]
      simp [qat,List.getD,add_comm]

def outVec (den front : ℕ) (T0 T4 : Vec) (blocks : List BlockIn) :=
  let st := blocks.foldl (qblockStep den front) ([(0,qvec T0),(4,qvec T4)],[])
  (qlookup st.1 0).getD []

theorem rat_sum (den front : ℕ) (T0 T4 : Vec) (blocks : List BlockIn) (i : List ℕ) :
    ratValue den front T0 T4 blocks i =
      ∑ c ∈ range i.length, (i.getD c 0 : ℚ) * (qat (outVec den front T0 T4 blocks) c).2 :=
  dot_sum i _

variable {X : Type} [Fintype X]

theorem initial_bound (i : List ℕ) (v : QVec) (init E : X → ℚ) (count : X → ℕ)
    (nz : ∀ s, init s ≠ 0 → count s < i.length)
    (bound : ∀ c ∈ range i.length, ∑ s with count s = c, init s * E s ≤
      (i.getD c 0 : ℚ) * (qat v c).2) :
    ∑ s, init s * E s ≤ dot i v := by
  rw [dot_sum]
  refine le_trans ?_ (sum_le_sum bound)
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun s _ => ?_
  by_cases z : init s = 0
  · simp [z]
  rw [sum_ite_eq _ (count s),if_pos (mem_range.mpr (nz s z))]

#print axioms initial_bound
#print axioms rat_sum
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
