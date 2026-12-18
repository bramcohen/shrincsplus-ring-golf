import Alias29Gate
namespace Alias29.SearchCost
open Finset BigOperators ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Alias29.Shortage Alt131
set_option maxHeartbeats 1500000
set_option maxRecDepth 100000
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]
def lost (G A : Ans → Bool) (f : ι → Ans) : List ι → ℕ → Bool
| [], _ => true
| _::_, 0 => true
| a::as, k+1 => if G (f a) then false else if A (f a) then lost G A f as k else lost G A f as (k+1)

theorem lost_update (G A : Ans → Bool) (f : ι → Ans) (v : Ans) {i : ι}
    {L : List ι} (h : i ∉ L) (k : ℕ) :
    lost G A (Function.update f i v) L k = lost G A f L k := by
  induction L generalizing k with
  | nil => rfl
  | cons a as ih =>
    simp only [List.mem_cons,not_or] at h
    cases k with
    | zero => rfl
    | succ k => simp only [lost,Function.update_of_ne (Ne.symm h.1),ih h.2]

def bit (A : Ans → Bool) (v : Ans) : ℝ := if A v then 1 else 0
def failT (G A : Ans → Bool) (L : List ι) (k : ℕ) (f : ι → Ans) : ℝ :=
  if lost G A f L k then 1 else 0

theorem failT_step (G A : Ans → Bool) (sub : ∀ v, G v → A v) (i : ι)
    (L : List ι) (hi : i ∉ L) (k : ℕ) :
    (𝔼 f, failT G A (i::L) (k+1) f) =
    (1-(𝔼 v, bit A v)) * (𝔼 f, failT G A L (k+1) f) +
    ((𝔼 v, bit A v)-(𝔼 v, bit G v)) * (𝔼 f, failT G A L k f) := by
  have hu (j : ℕ) (f : ι → Ans) (v : Ans) :
      failT G A L j (Function.update f i v) = failT G A L j f := by
    unfold failT; rw [lost_update G A f v hi]
  have e : (1-(𝔼 v, bit A v)) = (𝔼 v, (1-bit A v)) := by
    rw [expect_sub_distrib,Fintype.expect_const]
  rw [e,←expect_sub_distrib,←ex_coord i (fun v => 1-bit A v) _ (hu (k+1)),
    ←ex_coord i (fun v => bit A v - bit G v) _ (hu k),←expect_add_distrib]
  refine expect_congr rfl fun f _ => ?_
  by_cases g : G (f i) = true
  · simp [failT,lost,g,sub _ g,bit]
  · by_cases a : A (f i) = true <;> simp [failT,lost,g,a,bit]

theorem failT_le (G A : Ans → Bool) (sub : ∀ v, G v → A v)
    {x y u : ℝ} (eg : (𝔼 v, bit G v) = x) (ea : (𝔼 v, bit A v) = y)
    (hy : y ≤ 1) (hxy : x ≤ y) (hu : 0 ≤ u) (hb : y-x ≤ y*u)
    (L : List ι) (hl : L.Nodup) (k : ℕ) :
    (𝔼 f, failT G A L k f) ≤ (1-x)^L.length + u^k := by
  have h : 0 ≤ 1-x := sub_nonneg.mpr (hxy.trans hy)
  induction L generalizing k with
  | nil =>
    simp only [failT,lost,if_true,Fintype.expect_const,List.length_nil,pow_zero]
    exact le_add_of_nonneg_right (by positivity)
  | cons i L ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    cases k with
    | zero =>
      simp only [failT,lost,if_true,Fintype.expect_const,pow_zero]
      exact le_add_of_nonneg_left (by positivity)
    | succ k =>
      rw [failT_step G A sub i L hi k,ea,eg,List.length_cons,pow_succ (1-x)]
      refine (add_le_add (mul_le_mul_of_nonneg_left (ih hl (k+1)) (sub_nonneg.mpr hy))
        (mul_le_mul_of_nonneg_left (ih hl k) (sub_nonneg.mpr hxy))).trans ?_
      rw [pow_succ u]
      linarith only [mul_le_mul_of_nonneg_right hb (pow_nonneg hu k)]

#print axioms failT_le
end
end Alias29.SearchCost
