import HeavyMiddlePaths2752

/-! Round the guard and both backward outputs at every block.
The lower estimate is used only on the subtracted cumulative sum. -/
namespace Uniform2752.Heavy.Middle
open Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {I : Type} [Fintype I]

def Good (b : Block I) := ∀ i j, 0 ≤ b.plain i j ∧ 0 ≤ b.change i j

theorem pull_mono (b : Block I) (h : Good b) {s t : Vec I × Vec I} (le : s ≤ t) :
    pull b s ≤ pull b t := by
  have mono (X : I → I → ℚ) (hx : ∀ i j, 0 ≤ X i j) {v w : Vec I} (a : v ≤ w) :
      right X v ≤ right X w :=
    fun i => sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (a j) (hx i j)
  have x : ∀ i j, 0 ≤ b.plain i j := fun i j => (h i j).1
  have y : ∀ i j, 0 ≤ b.change i j := fun i j => (h i j).2
  exact ⟨mono _ x le.1,add_le_add (mono _ x le.2) (mono _ y le.1)⟩

theorem pair_mono (s : Vec I × Vec I) (h : 0 ≤ s) {v w : Vec I × Vec I} (le : v ≤ w) :
    pair s v ≤ pair s w :=
  add_le_add (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le.2 i) (h.1 i))
    (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le.1 i) (h.2 i))

def up (x : ℚ) : ℚ := (⌈x * 2^200⌉ : ℤ) / (2^200 : ℚ)
def down (x : ℚ) : ℚ := (⌊x * 2^200⌋ : ℤ) / (2^200 : ℚ)

theorem up_le (x : ℚ) : x ≤ up x :=
  (le_div_iff₀ (by norm_num : (0:ℚ)<2^200)).mpr (Int.le_ceil _)

theorem down_le (x : ℚ) : down x ≤ x :=
  (div_le_iff₀ (by norm_num : (0:ℚ)<2^200)).mpr (Int.floor_le _)

def quantize (r : ℚ → ℚ) (v : Vec I × Vec I) : Vec I × Vec I :=
  (fun i => r (v.1 i),fun i => r (v.2 i))

def evaluate (r : ℚ → ℚ) (ls : List (Block I)) (t : Vec I × Vec I) :=
  ls.foldr (fun b v => quantize r (pull b v)) (quantize r t)

theorem directed (ls : List (Block I)) (t : Vec I × Vec I) (ok : ∀ b ∈ ls, Good b) :
    evaluate down ls t ≤ ls.foldr pull t ∧ ls.foldr pull t ≤ evaluate up ls t := by
  have lo (v : Vec I × Vec I) : quantize down v ≤ v :=
    ⟨fun _ => down_le _,fun _ => down_le _⟩
  have hi (v : Vec I × Vec I) : v ≤ quantize up v :=
    ⟨fun _ => up_le _,fun _ => up_le _⟩
  induction ls with
  | nil => exact ⟨lo t,hi t⟩
  | cons b bs ih =>
    have h := ok b (by simp)
    obtain ⟨l,u⟩ := ih (fun c hc => ok c (by simp [hc]))
    exact ⟨(lo _).trans (pull_mono b h l),(pull_mono b h u).trans (hi _)⟩

#print axioms pull_mono
#print axioms pair_mono
#print axioms up_le
#print axioms down_le
#print axioms directed
end
end Uniform2752.Heavy.Middle
