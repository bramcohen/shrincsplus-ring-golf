import Mathlib
open Finset BigOperators
namespace ShrincsGolfCandidate.Match
open Classical in
noncomputable def pr {Ω : Type*} [Fintype Ω] (P : Ω → Prop) : ℝ := 𝔼 ω, if P ω then (1 : ℝ) else 0
section basic
variable {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']
lemma ex_le_ex {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) : 𝔼 ω, f ω ≤ 𝔼 ω, g ω :=
 expect_le_expect fun ω _ => h ω
lemma pr_mono {P Q : Ω → Prop} (h : ∀ ω, P ω → Q ω) : pr P ≤ pr Q := by
 classical
 refine ex_le_ex fun ω => ?_
 by_cases hp : P ω
 · simp [hp, h ω hp]
 · simp only [hp, if_false]; split_ifs <;> norm_num
lemma pr_card (P : Ω → Prop) [DecidablePred P] : pr P = #{ω | P ω} / Fintype.card Ω := by
 classical
 rw [pr, Fintype.expect_eq_sum_div_card, ← sum_boole]
 congr 1
 exact sum_congr rfl fun _ _ => by congr
lemma pr_or (P Q : Ω → Prop) : pr (fun ω => P ω ∨ Q ω) ≤ pr P + pr Q := by
 classical
 unfold pr
 rw [← expect_add_distrib]
 refine ex_le_ex fun ω => ?_
 by_cases hp : P ω <;> by_cases hq : Q ω <;> simp [hp, hq]
lemma ex_prod (f : Ω × Ω' → ℝ) : 𝔼 p, f p = 𝔼 a, 𝔼 b, f (a, b) := by
 rw [← univ_product_univ, expect_product]
lemma ex_equiv (e : Ω ≃ Ω') (f : Ω' → ℝ) : 𝔼 a, f (e a) = 𝔼 b, f b :=
 Fintype.expect_equiv e _ _ fun _ => rfl
lemma pr_equiv (e : Ω ≃ Ω') (P : Ω' → Prop) : pr (fun a => P (e a)) = pr P := by
 classical
 exact ex_equiv e fun b => if P b then (1 : ℝ) else 0
lemma ex_le_const [Nonempty Ω] {f : Ω → ℝ} {c : ℝ} (h : ∀ a, f a ≤ c) : 𝔼 a, f a ≤ c :=
 expect_le univ_nonempty fun a _ => h a
lemma pr_prod_le [Nonempty Ω] (P : Ω × Ω' → Prop) (ε : ℝ) (h : ∀ a, pr (fun b => P (a, b)) ≤ ε) :
  pr P ≤ ε := by
 classical
 unfold pr
 rw [ex_prod]
 exact ex_le_const h
lemma ex_fibre (π : Ω → Ω') [DecidableEq Ω'] (q : ℕ) (hq : ∀ b, #{a | π a = b} = q) [Nonempty Ω]
  (f : Ω' → ℝ) : 𝔼 a, f (π a) = 𝔼 b, f b := by
 have hc : Fintype.card Ω = Fintype.card Ω' * q := by
  rw [← card_univ, card_eq_sum_card_fiberwise (f := π) (t := univ) (fun _ _ => mem_univ _)]
  simp [hq]
 have h0 : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
 rw [hc, Nat.cast_mul] at h0
 have hs : ∑ a, f (π a) = q * ∑ b, f b := by
  rw [← sum_fiberwise (s := univ) (g := π) (f := fun a => f (π a)), mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_congr rfl (g := fun _ => f b) (fun a ha => by rw [(mem_filter.1 ha).2]), sum_const, hq,
   nsmul_eq_mul]
 rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, hs, hc, Nat.cast_mul,
  mul_comm (Fintype.card Ω' : ℝ), mul_div_mul_left _ _ (right_ne_zero_of_mul h0)]
end basic
def Bal {V R : Type*} [Fintype V] [Fintype R] [DecidableEq R] (res : V → R) : Prop :=
 ∀ r, #{v | res v = r} * Fintype.card R = Fintype.card V
section lists
variable {V R γ : Type*} [Fintype V] [Fintype R] [Fintype γ] [DecidableEq R] [DecidableEq V]
 [DecidableEq γ]
lemma ex_pull [Nonempty V] (res : V → R) (hb : Bal res) {ι : Type*} [Fintype ι] [DecidableEq ι]
  (e : ι → γ) (he : Function.Injective e) (F : (ι → R) → ℝ) :
  𝔼 h : γ → V, F (fun i => res (h (e i))) = 𝔼 f, F f := by
 classical
 obtain ⟨v0⟩ := ‹Nonempty V›
 have hR : 0 < Fintype.card R := Fintype.card_pos_iff.2 ⟨res v0⟩
 set q := Fintype.card V / Fintype.card R
 have hf : ∀ r, #{v | res v = r} = q := fun r => by
  show _ = Fintype.card V / Fintype.card R
  rw [← hb r, Nat.mul_div_cancel _ hR]
 have : Nonempty (γ → V) := ⟨fun _ => v0⟩
 refine ex_fibre (fun h : γ → V => fun i => res (h (e i)))
  (∏ x : γ, if x ∈ univ.image e then q else Fintype.card V) (fun f => ?_) F
 have : ({h : γ → V | (fun i => res (h (e i))) = f} : Finset (γ → V)) =
   Fintype.piFinset fun x => {v | ∀ i, e i = x → res v = f i} := by
  ext h
  simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, funext_iff]
  exact ⟨fun H x i hx => by rw [← hx]; exact H i, fun H i => H (e i) i rfl⟩
 rw [this, Fintype.card_piFinset]
 refine prod_congr rfl fun x _ => ?_
 split_ifs with hx
 · obtain ⟨i, _, rfl⟩ := mem_image.1 hx
   rw [← hf (f i)]
   congr 1; ext v
   simp only [mem_filter, mem_univ, true_and]
   exact ⟨fun H => H i rfl, fun H j hj => by rw [he hj]; exact H⟩
 · rw [← card_univ]
   congr 1; ext v
   simp only [mem_filter, mem_univ, true_and, iff_true]
   exact fun i hi => absurd (mem_image.2 ⟨i, mem_univ _, hi⟩) hx
end lists
end ShrincsGolfCandidate.Match
