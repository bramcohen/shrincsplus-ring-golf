import HighTerm
namespace Short2755.Primary.RootGame.HighTail
open Windows Grid.Join.CoverageSplit RateAudit FitsCert ShrincsGolfCandidate.CodeW Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

def excess (k : Fin 3) (H : List Choice) :=
  if H.length ≤ 28 then (0:ℚ) else
    umean Choice fun t => if RootPrice.passes (16*2^k.val) {h | h ∈ H} t then (1:ℚ) else 0

theorem positive (k : Fin 3) (H : List Choice) : 0 ≤ excess k H := by
  unfold excess
  split
  · exact le_rfl
  · apply umean_nonneg
    intro t
    split <;> norm_num

theorem unit (k : Fin 3) (H : List Choice) : excess k H ≤ 1 := by
  unfold excess
  split
  · norm_num
  · refine le_trans (umean_mono ?_) (umean_const Choice 1).le
    intro t
    split <;> norm_num

theorem small (k : Fin 3) (n : ℕ) (H : List Choice) (lo : n + H.length ≤ 28) :
    hits (excess k) n H = 0 := by
  induction n generalizing H with
  | zero =>
    rw [hits,excess,if_pos (by omega)]
  | succ n ih =>
    rw [hits]
    refine (umean_congr ?_).trans (umean_const Choice 0)
    intro x
    exact ih _ (by simp only [List.length_cons]; omega)

theorem large (k : Fin 3) (n : ℕ) (H : List Choice) :
    hits (excess k) n H ≤ 1 := by
  induction n generalizing H with
  | zero => exact unit k H
  | succ n ih =>
    rw [hits]
    exact (umean_mono fun x => ih (x::H)).trans (umean_const Choice 1).le

def finite : Prop :=
  ∀ k : Fin 3, ∀ n : ℕ, 29 ≤ n → n ≤ 128 →
    hits (excess k) n [] ≤ (units k n:ℚ)/2^200

theorem sufficient (test : finite) (k : Fin 3) (n : ℕ) :
    hits (excess k) n [] ≤ bound k n := by
  unfold bound fraction
  by_cases h : 129 ≤ n
  · rw [if_neg (by omega : ¬ n ≤ 128),if_pos h,zero_add]
    exact large _ _ _
  rw [if_pos (by omega : n ≤ 128),if_neg h,add_zero]
  by_cases low : n ≤ 28
  · rw [small _ _ _ (by simp [low])]
    positivity
  exact test k n (by omega) (by omega)
#print axioms sufficient
end
end Short2755.Primary.RootGame.HighTail
