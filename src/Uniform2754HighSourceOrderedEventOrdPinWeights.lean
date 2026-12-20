import Uniform2754HighSourceOrderedEventOrdPinContraction

/-! Normalize a transfer by nonnegative column weights. Zero-weight
columns are allowed. At the cyclic cut it is enough to require that
each diagonal entry outside the initial support vanishes. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Scan
open Finset
noncomputable section

variable {ι : Type*} [Fintype ι]
variable {u v w : ι → ℝ} {P Q A C : Kernel ι}

def Covers (u : ι → ℝ) (P : Kernel ι) (v : ι → ℝ) : Prop :=
  ∀ a, (∑ i, u i * P i a) ≤ v a

def norm (u : ι → ℝ) (P : Kernel ι) (v : ι → ℝ) : Kernel ι :=
  fun i a => u i * P i a / v a

def Scales (u : ι → ℝ) (P Q : Kernel ι) (v : ι → ℝ) : Prop :=
  ∀ i a, u i * P i a = Q i a * v a

theorem Covers.norm_ok (h : Covers u P v) (hu : ∀ i, 0 ≤ u i) (hp : Pos P) :
    Pos (norm u P v) ∧ Col (norm u P v) ∧ Scales u P (norm u P v) v := by
  have hn (i a) : 0 ≤ u i * P i a := mul_nonneg (hu i) (hp i a)
  have hv (a) : 0 ≤ v a := (sum_nonneg fun i _ => hn i a).trans (h a)
  refine ⟨fun i a => div_nonneg (hn i a) (hv a), ?_, ?_⟩
  · intro a
    simp only [norm,div_eq_mul_inv,← sum_mul]
    rw [← div_eq_mul_inv]
    rcases (hv a).eq_or_lt with hz | hz
    · simp [← hz]
    exact (div_le_one hz).mpr (h a)
  · intro i a
    unfold norm
    by_cases hz : v a = 0
    · have hle : u i * P i a ≤ v a :=
        (single_le_sum (f := fun j => u j * P j a) (fun j _ => hn j a) (mem_univ i)).trans (h a)
      rw [hz,mul_zero]
      exact le_antisymm (hz ▸ hle) (hn i a)
    exact (div_mul_cancel₀ _ hz).symm

theorem Scales.next (h : Scales u P Q v) (k : Scales v A C w) :
    Scales u (step P A) (step Q C) w := by
  intro i a
  rw [step,step,mul_sum,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_assoc,h,mul_assoc,k,mul_assoc]

variable [DecidableEq ι] {r s : ℝ}

theorem scaled_trace (B : List (List (Kernel ι))) (hb : ∀ L ∈ B, Contracts r L)
    (hr : 0 ≤ r) (hq : Pos Q) (hc : Col Q)
    (hu : ∀ i, 0 ≤ u i) (hs : 0 ≤ s) (hv : ∀ i, v i ≤ s * u i)
    (h : Scales u P (B.flatten.foldl step Q) v) (hz : ∀ i, u i = 0 → P i i = 0) :
    (∑ i, P i i) ≤ s * (1 + (Fintype.card ι : ℝ)^2 * r^B.length) := by
  have hn : Pos (B.flatten.foldl step Q) := by
    have hall : ∀ A ∈ B.flatten, Pos A := by
      intro A ha
      obtain ⟨L,hl,ha⟩ := List.mem_flatten.mp ha
      exact ((hb L hl).1 A ha).1
    suffices ∀ L : List (Kernel ι), (∀ A ∈ L, Pos A) → ∀ M, Pos M → Pos (L.foldl step M) from
      this _ hall Q hq
    intro L
    induction L with
    | nil => exact fun _ _ hm => hm
    | cons A L ih =>
      exact fun ha M hm => ih (fun X hx => ha X (List.mem_cons_of_mem _ hx))
        _ (hm.step_pos (ha _ (by simp)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (trace_blocks hq hc B hb hr) hs)
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rcases (hu i).eq_or_lt with hi | hi
  · rw [hz i hi.symm]
    exact mul_nonneg hs (hn _ _)
  apply le_of_mul_le_mul_left _ hi
  rw [h]
  refine (mul_le_mul_of_nonneg_left (hv i) (hn i i)).trans ?_
  exact le_of_eq (by ring)

/-- Pair weights before column normalization. -/
def liftPair (u : ι → ℝ) (D : Kernel ι) : Kernel ι :=
  fun i j => u i * u j * D i j

theorem Scales.pair_eq (h : Scales u P Q v) (D : Kernel ι) :
    pair (liftPair u D) P = liftPair v (pair D Q) := by
  funext a b
  by_cases he : a = b
  · simp [liftPair,pair,he]
  simp only [pair,liftPair,if_neg he,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  calc
    _ = (u i * P i a) * (u j * P j b) * D i j := by ring
    _ = _ := by rw [h,h]; ring

theorem pair_test (h : Scales u P Q v) (D : Kernel ι)
    (hu : ∀ i, 0 ≤ v i) (hz : ∀ i, v i = 0 → ∀ j, Q j i = 0)
    (hd : ∀ a b, pair (liftPair u D) P a b ≤ r * liftPair v (apart ι) a b)
    (hr : 0 ≤ r) (a b : ι) : pair D Q a b ≤ r * apart ι a b := by
  have hnn : 0 ≤ r * apart ι a b := by
    unfold apart
    split <;> simp [hr]
  rcases (hu a).eq_or_lt with ha | ha
  · simpa [pair,hz a ha.symm] using hnn
  rcases (hu b).eq_or_lt with hb | hb
  · simpa [pair,hz b hb.symm] using hnn
  apply le_of_mul_le_mul_left _ (mul_pos ha hb)
  have hk := hd a b
  rw [h.pair_eq,liftPair,liftPair,mul_left_comm r] at hk
  exact hk

#print axioms Covers.norm_ok
#print axioms Scales.next
#print axioms scaled_trace
#print axioms pair_test
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Scan
