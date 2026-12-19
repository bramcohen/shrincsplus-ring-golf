import Uniform2754HighSourceOrderedEventSpecialGC
import Uniform2754HighSourceOrderedEventComp
/-!
The special histories and the link to `GCs` (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive.

* `SpecH roots t n T c` : the first slice and every slice of the history have no ordinary pair
  (every bond of the history is a bond to a root).
* `GCs_eq_sum` : `GCs n t T` is the sum over the special histories of `HW`.
* `HW_empty` : the empty history has weight 1 (at most one root per date).
* `conn_spec_le` : the connected special histories from the empty first slice weigh at most
  `GCs n t empty - 1`.
* `conn_spec_le_cg` : with the supersolution, at most `Cg Gamma n t - 1`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

/-- No ordinary pair in the first slice nor in any slice of the history. -/
def SpecH (roots : ℕ → Finset Site) (t n : ℕ) (T : Finset Site) (c : Fin n → Finset Site) : Prop :=
  ordPairs (roots t) T = 0 ∧ ∀ i : Fin n, ordPairs (roots (t + 1 + i.val)) (c i) = 0

theorem ordPairs_sub_roots (R T : Finset Site) (h : T ⊆ R) : ordPairs R T = 0 := by
  unfold ordPairs
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x hx
  have hx' : x ∈ R := by
    rcases Finset.mem_union.mp hx with h' | h'
    · exact h h'
    · exact h'
  intro hh
  exact hh.2.1 hx'

section SG
variable (q : ℚ) (r F : ℕ → ℚ) (roots : ℕ → Finset Site) (a b : ℕ → ℚ)

theorem GCs_eq_sum :
    ∀ (n t : ℕ) (T : Finset Site),
      GCs q r F roots a b n t T =
        ∑ h : Fin n → Finset Site,
          if SpecH roots t n T h then HW q r F roots a b n t T h else 0 := by
  intro n
  induction n with
  | zero =>
    intro t T
    by_cases hT : T ⊆ roots t
    · have hs : SpecH roots t 0 T (fun i => ∅) :=
        ⟨ordPairs_sub_roots _ _ hT, fun i => i.elim0⟩
      simp only [GCs, HW, if_pos hT]
      rw [Finset.sum_eq_single (fun i => ∅)]
      · rw [if_pos hs]
      · intro c _ hc
        exact absurd (Subsingleton.elim _ _) hc
      · intro hh
        exact absurd (Finset.mem_univ _) hh
    · simp only [GCs, HW, if_neg hT]
      simp
  | succ n ih =>
    intro t T
    by_cases hg : ordPairs (roots t) T = 0
    · have hpr : pairsOf (T ∪ roots t) = rootPairs (roots t) T := by
        have := pairsOf_split (roots t) T
        rw [hg, add_zero] at this
        exact this
      -- pointwise form of the summand
      have hpt : ∀ h : Fin (n + 1) → Finset Site,
          (if SpecH roots t (n + 1) T h then HW q r F roots a b (n + 1) t T h else 0) =
            (1 + a t) ^ (T ∩ roots t).card *
              ((1 + b t) ^ rootPairs (roots t) T *
                (if h 0 ⊆ kids (T ∪ roots t) ∧ coreOK (roots t) T (h 0) then
                  pp q r F t ^ (h 0).card *
                    (if SpecH roots (t + 1) n (h 0) (Fin.tail h) then
                      HW q r F roots a b n (t + 1) (h 0) (Fin.tail h) else 0)
                else 0)) := by
        intro h
        have hiff : SpecH roots t (n + 1) T h ↔ SpecH roots (t + 1) n (h 0) (Fin.tail h) := by
          constructor
          · rintro ⟨_, hall⟩
            refine ⟨?_, fun j => ?_⟩
            · have := hall 0
              simpa using this
            · have := hall j.succ
              have e : t + 1 + (j.succ : Fin (n + 1)).val = t + 1 + 1 + j.val := by
                simp only [Fin.val_succ]; omega
              rw [e] at this
              exact this
          · rintro ⟨h0, hrest⟩
            refine ⟨hg, fun i => ?_⟩
            refine Fin.cases ?_ (fun j => ?_) i
            · simpa using h0
            · have := hrest j
              have e : t + 1 + (j.succ : Fin (n + 1)).val = t + 1 + 1 + j.val := by
                simp only [Fin.val_succ]; omega
              rw [e]
              exact this
        by_cases hS : SpecH roots (t + 1) n (h 0) (Fin.tail h)
        · rw [if_pos (hiff.mpr hS), if_pos hS]
          simp only [HW, pp, hpr]
        · rw [if_neg (fun hh => hS (hiff.mp hh)), if_neg hS]
          simp
      rw [Finset.sum_congr rfl (fun h _ => hpt h)]
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      simp only [GCs, if_pos hg]
      refine congrArg _ (congrArg _ ?_)
      rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Finset Site)).sum_comp, Fintype.sum_prod_type]
      have hpow : (kids (T ∪ roots t)).powerset =
          (Finset.univ : Finset (Finset Site)).filter (fun T' => T' ⊆ kids (T ∪ roots t)) := by
        ext T'
        simp
      rw [hpow, Finset.sum_filter]
      refine Finset.sum_congr rfl fun T' _ => ?_
      simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.tail_cons]
      by_cases h1 : T' ⊆ kids (T ∪ roots t)
      · by_cases h2 : coreOK (roots t) T T'
        · simp only [h1, h2, and_self, if_true]
          rw [← Finset.mul_sum, ih (t + 1) T']
          rfl
        · simp [h1, h2]
      · simp [h1]
    · -- the gate fails: both sides vanish
      have hz : ∀ h : Fin (n + 1) → Finset Site, ¬ SpecH roots t (n + 1) T h := fun h hh => hg hh.1
      simp only [GCs, if_neg hg]
      rw [Finset.sum_eq_zero]
      intro h _
      rw [if_neg (hz h)]

theorem conn_spec_le (hr : RatesOK q r F) (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t)
    (hR : ∀ t, pairsOf (roots t) = 0) (n t : ℕ) :
    ∑ c ∈ (((Finset.univ : Finset (Fin n → Finset Site)).filter (fun c => Conn c)).filter
        (fun c => SpecH roots t n ∅ c)), HW q r F roots a b n t ∅ c ≤
      GCs q r F roots a b n t ∅ - 1 := by
  set E : Fin n → Finset Site := fun _ => ∅ with hE
  have hEs : SpecH roots t n ∅ E :=
    ⟨ordPairs_sub_roots _ _ (Finset.empty_subset _), fun i =>
      ordPairs_sub_roots _ _ (Finset.empty_subset _)⟩
  have hGC : GCs q r F roots a b n t ∅ =
      ∑ c ∈ (Finset.univ : Finset (Fin n → Finset Site)).filter (fun c => SpecH roots t n ∅ c),
        HW q r F roots a b n t ∅ c := by
    rw [GCs_eq_sum q r F roots a b n t ∅, Finset.sum_filter]
  have hEm : E ∈ (Finset.univ : Finset (Fin n → Finset Site)).filter
      (fun c => SpecH roots t n ∅ c) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEs⟩
  have hsplit := Finset.add_sum_erase _ (fun c => HW q r F roots a b n t ∅ c) hEm
  have hW1 : HW q r F roots a b n t ∅ E = 1 := HW_empty q r F roots a b hR n t
  have hsub : (((Finset.univ : Finset (Fin n → Finset Site)).filter (fun c => Conn c)).filter
        (fun c => SpecH roots t n ∅ c)) ⊆
      ((Finset.univ : Finset (Fin n → Finset Site)).filter
        (fun c => SpecH roots t n ∅ c)).erase E := by
    intro c hc
    rw [Finset.mem_filter, Finset.mem_filter] at hc
    rw [Finset.mem_erase, Finset.mem_filter]
    refine ⟨?_, Finset.mem_univ _, hc.2⟩
    intro hce
    obtain ⟨v0, hv0, _⟩ := hc.1.2
    rw [hce] at hv0
    exact Finset.notMem_empty _ hv0
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun c => HW q r F roots a b n t ∅ c)
    (fun c _ _ => HW_nonneg hr roots ha hb n t ∅ c)
  rw [hGC]
  rw [hW1] at hsplit
  linarith

theorem conn_spec_le_cg (hr : RatesOK q r F) (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t)
    (hR : ∀ t, pairsOf (roots t) = 0) (hroot1 : ∀ t, (roots t).card ≤ 1)
    (S : ℕ → Site → ℚ) (Γ : ℕ → ℚ)
    (hS0 : ∀ t x, 0 ≤ S t x) (hΓ1 : ∀ t, 1 ≤ Γ t)
    (hGam : ∀ t, ∏ x ∈ roots t, ∏ c ∈ kids {x}, (1 + pp q r F t * S (t + 1) c) ≤ Γ t)
    (hHit : ∀ t x, x ∈ roots t → 1 + a t ≤ S t x)
    (hEv : ∀ t x, x ∉ roots t → (sh x ∈ roots t ∨ ∃ y ∈ roots t, sh y = x) →
      (1 + b t) * ∏ c ∈ kids {x}, (1 + pp q r F t * S (t + 1) c) ≤ S t x)
    (hGen : ∀ t x, x ∉ roots t → ¬ (sh x ∈ roots t ∨ ∃ y ∈ roots t, sh y = x) →
      (∏ c ∈ kids {x}, (1 + pp q r F t * S (t + 1) c)) - 1 ≤ S t x) (n t : ℕ) :
    ∑ c ∈ (((Finset.univ : Finset (Fin n → Finset Site)).filter (fun c => Conn c)).filter
        (fun c => SpecH roots t n ∅ c)), HW q r F roots a b n t ∅ c ≤ Cg Γ n t - 1 := by
  have h1 := conn_spec_le q r F roots a b hr ha hb hR n t
  have h2 := GCs_le hr roots S Γ ha hb hroot1 hS0 hΓ1 hGam hHit hEv hGen n t ∅
  rw [Finset.prod_empty, mul_one] at h2
  linarith

end SG

end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
