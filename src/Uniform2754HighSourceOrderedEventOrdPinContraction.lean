import Uniform2754HighSourceOrderedEventOrdPinTrace

/-! A contraction test for each short block suffices even when the
blocks use different kernels. The prefix may be any nonnegative
matrix with column sums at most one. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Scan
open Finset
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {P A D F : Kernel ι} {s r : ℝ}

theorem pair_scale (ha : Pos A) (h : ∀ a b, D a b ≤ s * F a b) (a b : ι) :
    pair D A a b ≤ s * pair F A a b := by
  by_cases he : a = b
  · simp [pair,he]
  simp only [pair,if_neg he,mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h i j) (ha _ _)) (ha _ _)

theorem pairs_scale (L : List (Kernel ι)) (ha : ∀ A ∈ L, Pos A)
    (h : ∀ a b, D a b ≤ s * F a b) (a b : ι) :
    L.foldl pair D a b ≤ s * L.foldl pair F a b := by
  induction L generalizing D F with
  | nil => exact h a b
  | cons A L ih =>
    exact ih (fun B hb => ha B (List.mem_cons_of_mem _ hb))
      (pair_scale (ha _ (by simp)) h)

def Contracts (r : ℝ) (L : List (Kernel ι)) : Prop :=
  (∀ A ∈ L, Pos A ∧ Col A) ∧
  ∀ a b, L.foldl pair (apart ι) a b ≤ r * apart ι a b

theorem blocks_contract (B : List (List (Kernel ι))) (hb : ∀ L ∈ B, Contracts r L)
    (hr : 0 ≤ r) (a b : ι) :
    B.flatten.foldl pair (apart ι) a b ≤ r^B.length * apart ι a b := by
  induction B with
  | nil => simp
  | cons L B ih =>
    have hL := hb L (by simp)
    have hB : ∀ K ∈ B, Contracts r K :=
      fun K hk => hb K (List.mem_cons_of_mem _ hk)
    have hA : ∀ A ∈ B.flatten, Pos A := by
      intro A h
      obtain ⟨K,hk,ha⟩ := List.mem_flatten.mp h
      exact ((hB K hk).1 A ha).1
    rw [List.flatten_cons,List.foldl_append,List.length_cons,pow_succ',mul_assoc]
    exact (pairs_scale _ hA hL.2 a b).trans (mul_le_mul_of_nonneg_left (ih hB) hr)

theorem trace_blocks (hp : Pos P) (hc : Col P) (B : List (List (Kernel ι)))
    (hb : ∀ L ∈ B, Contracts r L) (hr : 0 ≤ r) :
    (∑ i, B.flatten.foldl step P i i) ≤
      1 + (Fintype.card ι : ℝ)^2 * r^B.length := by
  apply trace_steps hp hc _ _ (pow_nonneg hr _)
  · intro a b
    refine (blocks_contract B hb hr a b).trans
      (mul_le_of_le_one_right (pow_nonneg hr _) ?_)
    unfold apart
    split <;> norm_num
  · intro A h
    obtain ⟨L,hl,ha⟩ := List.mem_flatten.mp h
    exact (hb L hl).1 A ha

#print axioms trace_blocks
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Scan
