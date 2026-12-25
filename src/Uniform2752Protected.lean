-- Derived from Alias29PortRaw.node_raw and Alias29PortNode.pr_cntS_le.
import Alias29PortRaw
import Uniform2752Fresh
open Finset BigOperators ShrincsGolfCandidate.Match
set_option autoImplicit false
namespace Uniform2752.Protected
section raw
variable {V R γ : Type*} [Fintype V] [Fintype R] [Fintype γ] [DecidableEq R] [DecidableEq V]
  [DecidableEq γ]
set_option maxHeartbeats 1800000
theorem protectedCount [Nonempty V] {N : Type*} [DecidableEq N] (π : V → N) (κ : ℝ) (hκ : ∀ y, (#{v | π v = y} : ℝ) ≤ κ * Fintype.card V)
    (res : N → R) (U I J : Finset γ) (hd : Disjoint I J)
    (hI : I ⊆ U) (hJ : J ⊆ U) {n M T : ℕ} (hn : n ≤ #I) (hm : n ≤ #J) (hM : #U ≤ M) (δ : ℝ)
    (base : ℝ) (d0 : 0 ≤ δ)
    (regular : ∀ A B : Finset γ, Disjoint A B → n ≤ #A → n ≤ #B →
      pr (fun h => cntS (fun v => res (π v)) A B h < T) ≤ base)
    (reduced : ∀ A B : Finset γ, Disjoint A B → n-2 ≤ #A → n-2 ≤ #B →
      pr (fun h => cntS (fun v => res (π v)) A B h < T) ≤ δ) :
    pr (fun h : γ → V => cntU res U I J (fun x => π (h x)) < T) ≤ base
      + (M : ℝ) ^ 2 * (κ * δ)
      + (M : ℝ) ^ 4 * κ ^ 2 := by
  classical
  have hV : (0 : ℝ) < Fintype.card V := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card V)
  have κ0 : 0 ≤ κ := by
    have := (Nat.cast_nonneg (α := ℝ) _).trans (hκ (π (Classical.arbitrary V)))
    exact nonneg_of_mul_nonneg_left this hV
  set E1 : (γ → V) → Prop := fun h => cntS (fun v => res (π v)) I J h < T
  set E2 : γ × γ → (γ → V) → Prop := fun a h => π (h a.1) = π (h a.2) ∧ cntS (fun v => res (π v)) (I \ {a.1, a.2}) (J \ {a.1, a.2}) h < T
  set E3 : (γ × γ) × (γ × γ) → (γ → V) → Prop := fun a h => π (h a.1.1) = π (h a.1.2) ∧ π (h a.2.1) = π (h a.2.2)
  set Q : Finset ((γ × γ) × (γ × γ)) := (U.offDiag ×ˢ U.offDiag).filter
    fun a => a.1.1 ≠ a.2.1 ∧ a.1.1 ≠ a.2.2
  have cover : ∀ h : γ → V, cntU res U I J (fun x => π (h x)) < T →
      (E1 h ∨ ∃ a ∈ U.offDiag, E2 a h) ∨ ∃ a ∈ Q, E3 a h := by
    intro h hlt
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨h1, h2⟩, h3⟩ := hcon
    by_cases hc : ∃ a ∈ U.offDiag, π (h a.1) = π (h a.2)
    · obtain ⟨a, ha, hab⟩ := hc
      have h2' : T ≤ cntS (fun v => res (π v)) (I \ {a.1, a.2}) (J \ {a.1, a.2}) h := by
        by_contra hh; exact h2 a ha ⟨hab, not_le.1 hh⟩
      have hu : ∀ x ∈ U, x ≠ a.1 → x ≠ a.2 → Uniq U (fun x => π (h x)) x := by
        intro x hx hx1 hx2 y hy hyx hyv
        refine h3 ((x, y), a) ?_ ⟨hyv.symm, hab⟩
        simp only [Q, mem_filter, mem_product, mem_offDiag]
        exact ⟨⟨⟨hx, hy, hyx.symm⟩, mem_offDiag.1 ha⟩, hx1, hx2⟩
      refine absurd (h2'.trans (card_le_card ?_)) (not_le.2 hlt)
      intro p hp
      simp only [mem_filter, mem_product, mem_sdiff, mem_insert, mem_singleton, not_or] at hp ⊢
      obtain ⟨⟨⟨p1, p2, p3⟩, p4, p5, p6⟩, p7⟩ := hp
      exact ⟨⟨p1, p4⟩, hu _ (hI p1) p2 p3, hu _ (hJ p4) p5 p6, p7⟩
    · push Not at hc
      have hu : ∀ x ∈ U, Uniq U (fun x => π (h x)) x := fun x hx y hy hyx => hc (y, x) (mem_offDiag.2 ⟨hy, hx, hyx⟩)
      refine absurd ((not_lt.1 h1).trans (card_le_card ?_)) (not_le.2 hlt)
      intro p hp
      simp only [mem_filter, mem_product] at hp ⊢
      exact ⟨hp.1, hu _ (hI hp.1.1), hu _ (hJ hp.1.2), hp.2⟩
  have cU : (#U.offDiag : ℝ) ≤ (M : ℝ) ^ 2 := by
    have : #U.offDiag ≤ M ^ 2 := by
      rw [offDiag_card, sq]; exact (Nat.sub_le _ _).trans (Nat.mul_le_mul hM hM)
    exact_mod_cast this
  have cQ : (#Q : ℝ) ≤ (M : ℝ) ^ 4 := by
    calc (#Q : ℝ) ≤ #U.offDiag * #U.offDiag := by
          exact_mod_cast (card_filter_le _ _).trans (card_product _ _).le
      _ ≤ (M : ℝ) ^ 2 * (M : ℝ) ^ 2 := by gcongr
      _ = _ := by ring
  have b1 : pr E1 ≤ base := regular I J hd hn hm
  have b2 : pr (fun h => ∃ a ∈ U.offDiag, E2 a h) ≤
      #U.offDiag * (κ * δ) := by
    refine pr_exists _ _ _ fun a ha => ?_
    obtain ⟨_, _, hne⟩ := mem_offDiag.1 ha
    have sz : ∀ K : Finset γ, #K - #(({a.1, a.2} : Finset γ) ∩ K) ≤ #(K \ {a.1, a.2}) := fun K => by
      have := card_sdiff_add_card_inter K {a.1, a.2}
      rw [inter_comm] at this
      omega
    have two : #(({a.1, a.2} : Finset γ) ∩ I) + #(({a.1, a.2} : Finset γ) ∩ J) ≤ 2 := by
      rw [← card_union_of_disjoint (disjoint_of_subset_left inter_subset_right
        (disjoint_of_subset_right inter_subset_right hd))]
      exact (card_le_card (union_subset inter_subset_left inter_subset_left)).trans card_le_two
    have sI := sz I
    have sJ := sz J
    have hd' := disjoint_of_subset_left (sdiff_subset (s := I) (t := {a.1, a.2}))
      (disjoint_of_subset_right (sdiff_subset (s := J) (t := {a.1, a.2})) hd)
    have main : pr (fun h => cntS (fun v => res (π v)) (I \ {a.1, a.2}) (J \ {a.1, a.2}) h < T) ≤ δ := by
      exact reduced _ _ hd' (by omega) (by omega)
    refine (pr_coord_le π κ hκ a.1 (fun h => π (h a.2))
      (fun h => cntS (fun v => res (π v)) (I \ {a.1, a.2}) (J \ {a.1, a.2}) h < T) ?_ ?_).trans
      (mul_le_mul_of_nonneg_left main κ0)
    · intro h v; simp [Function.update_of_ne hne.symm]
    · intro h v
      have : cntS (fun v => res (π v)) (I \ {a.1, a.2}) (J \ {a.1, a.2}) (Function.update h a.1 v)
          = cntS (fun v => res (π v)) (I \ {a.1, a.2}) (J \ {a.1, a.2}) h := by
        unfold cntS
        congr 1
        refine filter_congr fun p hp => ?_
        simp only [mem_product, mem_sdiff, mem_insert, mem_singleton, not_or] at hp
        rw [Function.update_of_ne hp.1.2.1, Function.update_of_ne hp.2.2.1]
      rw [this]
  have b3 : pr (fun h => ∃ a ∈ Q, E3 a h) ≤ #Q * κ ^ 2 := by
    refine pr_exists _ _ _ fun a ha => ?_
    simp only [Q, mem_filter, mem_product, mem_offDiag] at ha
    obtain ⟨⟨⟨_, _, n1⟩, _, _, n2⟩, n3, n4⟩ := ha
    have one : pr (fun h : γ → V => π (h a.2.1) = π (h a.2.2)) ≤ κ := by
      have := pr_coord_le π κ hκ a.2.1 (fun h => π (h a.2.2)) (fun _ => True)
        (fun h v => by simp [Function.update_of_ne n2.symm]) (fun _ _ => Iff.rfl)
      simp only [and_true] at this
      exact this.trans (mul_le_of_le_one_right κ0 (pr_le_one _))
    refine (pr_coord_le π κ hκ a.1.1 (fun h => π (h a.1.2)) (fun h => π (h a.2.1) = π (h a.2.2)) ?_ ?_).trans
      ((mul_le_mul_of_nonneg_left one κ0).trans (le_of_eq (sq κ).symm))
    · intro h v; simp [Function.update_of_ne n1.symm]
    · intro h v; simp [Function.update_of_ne n3.symm, Function.update_of_ne n4.symm]
  have p0 : 0 ≤ κ * δ := mul_nonneg κ0 d0
  calc _ ≤ _ := pr_mono cover
    _ ≤ (pr E1 + pr fun h => ∃ a ∈ U.offDiag, E2 a h) + pr fun h => ∃ a ∈ Q, E3 a h :=
        (pr_or _ _).trans (add_le_add_left (pr_or _ _) _)
    _ ≤ _ := add_le_add (add_le_add b1 (b2.trans (mul_le_mul_of_nonneg_right cU p0)))
        (b3.trans (mul_le_mul_of_nonneg_right cQ (by positivity)))


#print axioms protectedCount
end raw
end Uniform2752.Protected
namespace Uniform2752.Residues
open ShrincsGolfCandidate.Match
open Uniform2752.Clash (Limb limb)
noncomputable section
variable {γ : Type} [Fintype γ] [DecidableEq γ]

theorem subsetCount {l m n T : ℕ} (pos : 0 < m) (I J : Finset γ) (hd : Disjoint I J)
    (hn : n ≤ #I) (hm : n ≤ #J) :
    pr (fun h => cntS (matchLabel (2^64) l m pos) I J h < T) ≤ Failed l m n T pos := by
  classical
  obtain ⟨I', hI, cI⟩ := exists_subset_card_eq hn
  obtain ⟨J', hJ, cJ⟩ := exists_subset_card_eq hm
  set e1 : Fin n → γ := fun i => ((I'.equivFinOfCardEq cI).symm i : γ)
  set e2 : Fin n → γ := fun i => ((J'.equivFinOfCardEq cJ).symm i : γ)
  have m1 : ∀ i, e1 i ∈ I := fun i => hI ((I'.equivFinOfCardEq cI).symm i).2
  have m2 : ∀ i, e2 i ∈ J := fun i => hJ ((J'.equivFinOfCardEq cJ).symm i).2
  have i1 : Function.Injective e1 := Subtype.val_injective.comp (Equiv.injective _)
  have i2 : Function.Injective e2 := Subtype.val_injective.comp (Equiv.injective _)
  have he : Function.Injective (Sum.elim e1 e2) :=
    i1.sumElim i2 fun a b hab => disjoint_left.1 hd (m1 a) (hab ▸ m2 b)
  let res := matchLabel (2^64) l m pos
  refine fresh_pair pos (show (γ → Limb l) ≃ Unit × (γ → Limb l) from
    ⟨fun f => ((),f),Prod.snd,fun _ => rfl,fun _ => rfl⟩)
    (fun _ => Sum.elim e1 e2) _ (fun _ _ _ => he) ?_
  intro _ h short
  have hle : cnt (fun i => res (h (e1 i))) (fun j => res (h (e2 j))) ≤ cntS res I J h := by
    refine card_le_card_of_injOn (fun p => (e1 p.1, e2 p.2)) ?_ ?_
    · intro p hp
      have := (mem_filter.1 hp).2
      simp only [coe_filter, Set.mem_ofPred_eq, mem_product]
      exact ⟨⟨m1 _, m2 _⟩, this⟩
    · rintro ⟨a, b⟩ _ ⟨a', b'⟩ _ hab
      simp only [Prod.mk.injEq] at hab
      rw [i1 hab.1, i2 hab.2]
  exact hle.trans_lt short
#print axioms subsetCount
end
end Uniform2752.Residues
