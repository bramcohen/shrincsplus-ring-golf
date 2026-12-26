import Uniform2752FinalPCstDefs

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): the counting bound for the least history mass of `CstPhys`
(`hcard` of the terminal clause), general in `k : Fin 3`.
Statement first: `historyCard k z S g hH`: if `Paired.History (routeOf k) Prod.fst w S 11 M g`
holds at the least mass `M = minHistoryMass k 11 S g`, for the walk `w` of the core `z`
(`fromRoute (coreWord k z)`), then `S.card ≤ minHistoryMass k 11 S g` in `ℚ≥0`.
Proof: `card_le_keys`, the pigeonhole: a `Sparse p key S d M` set has at most
`#(key '' S) * M` elements (fibres of `x ↦ (key x, dirs d..43)` are admissible subsets, so each
has at most `M / 2^(44-d)` elements, and there are at most `#(key '' S) * 2^(44-d)` fibres);
`centered` and `released` have a constant key, `pending` has the keys `≠ z.1`
(History pending: `(p x).site 0 ≠ w.site 0`, `(p x).site 0 = x.1`), at most `width k - 1`; the
`released` mass carries the factor `prepaid ≥ 1` (`Paired.prepaidPos`, from `Available`).
The hypotheses are jointly satisfiable: the only one is `hH` (the `History` at the least
mass), which holds for the singleton sets of the walk's own classes. -/

namespace Uniform2754.ChainDetailed.Product
open Finset Short2755.Primary.RootGame Short2755.Primary.RootGame.Alias29
open Reentry Contacts Paths
open scoped Classical BigOperators NNRat
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000

theorem sparse_nonneg {X K : Type} (p : X → Path) (key : X → K) (S : Finset X) (d : ℕ) (M : ℚ)
    (h : Reentry.Sparse p key S d M) : 0 ≤ M := by
  have h0 := h ∅ (empty_subset _) (by intro x hx; simp at hx)
  simpa using h0

theorem card_le_keys {X K : Type} [DecidableEq K] (p : X → Path) (key : X → K) (S : Finset X) (d : ℕ) (M : ℚ)
    (h : Reentry.Sparse p key S d M) :
    (S.card : ℚ) ≤ ((S.image key).card : ℚ) * M := by
  have hM := sparse_nonneg p key S d M h
  let f : X → K × (Fin (44 - d) → Bool) := fun x => (key x, fun i => (p x).dir (d + i.val))
  have hfib : ∀ y ∈ S.image f, ((S.filter fun x => f x = y).card : ℚ) ≤ M / 2 ^ (44 - d) := by
    intro y _
    rw [le_div_iff₀ (by positivity)]
    refine h _ (filter_subset _ _) ?_
    intro x hx x' hx'
    have hx2 := (mem_filter.mp hx).2
    have hx2' := (mem_filter.mp hx').2
    have e : f x = f x' := hx2.trans hx2'.symm
    refine ⟨(Prod.ext_iff.mp e).1, fun i hdi hi44 => ?_⟩
    have e2 : (fun i : Fin (44 - d) => (p x).dir (d + i.val)) =
        fun i : Fin (44 - d) => (p x').dir (d + i.val) := (Prod.ext_iff.mp e).2
    have e3 := congrFun e2 ⟨i - d, by omega⟩
    simpa only [show d + (i - d) = i by omega] using e3
  have hcard : ((S.image f).card : ℚ) ≤ ((S.image key).card : ℚ) * 2 ^ (44 - d) := by
    have hsub : S.image f ⊆ (S.image key) ×ˢ (univ : Finset (Fin (44 - d) → Bool)) := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      exact mem_product.mpr ⟨mem_image_of_mem _ hx, mem_univ _⟩
    have h3 := card_le_card hsub
    rw [card_product, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h3
    exact_mod_cast h3
  calc (S.card : ℚ) = ∑ y ∈ S.image f, ((S.filter fun x => f x = y).card : ℚ) := by
        exact_mod_cast card_eq_sum_card_image f S
    _ ≤ ∑ y ∈ S.image f, M / 2 ^ (44 - d) := sum_le_sum hfib
    _ = ((S.image f).card : ℚ) * (M / 2 ^ (44 - d)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (((S.image key).card : ℚ) * 2 ^ (44 - d)) * (M / 2 ^ (44 - d)) :=
        mul_le_mul_of_nonneg_right hcard (div_nonneg hM (by positivity))
    _ = ((S.image key).card : ℚ) * M := by field_simp

theorem historyCard (k : Fin 3) (z : Reentry.Core k) (S : Finset (Reentry.Core k))
    (g : Paired.Status)
    (hH : Paired.History (Reentry.routeOf k) Prod.fst (fromRoute (Reentry.coreWord k z)) S 11
      (minHistoryMass k 11 S g : ℚ) g) :
    (S.card : ℚ≥0) ≤ minHistoryMass k 11 S g := by
  have key : ∀ (K : Type) [DecidableEq K] (kf : Reentry.Core k → K) (n d : ℕ), (S.image kf).card ≤ n →
      (S.card : ℚ≥0) ≤ (n : ℚ≥0) * minSparseMass (Reentry.routeOf k) kf S d := by
    intro K _ kf n d hn
    have hs := sparse_minSparseMass (Reentry.routeOf k) kf S d
    have h1 := card_le_keys (Reentry.routeOf k) kf S d _ hs
    have h2 : ((S.image kf).card : ℚ) ≤ n := by exact_mod_cast hn
    have h0 := sparse_nonneg _ _ _ _ _ hs
    have h4 : (S.card : ℚ) ≤ n * (minSparseMass (Reentry.routeOf k) kf S d : ℚ) :=
      h1.trans (mul_le_mul_of_nonneg_right h2 h0)
    exact_mod_cast h4
  have hone : (S.image (Reentry.blank : Reentry.Core k → Unit)).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro a _ b _
    rfl
  cases g with
  | centered =>
    have h1 := key Unit Reentry.blank 1 (4 * 11) hone
    simpa only [minHistoryMass, Nat.cast_one, one_mul] using h1
  | pending =>
    have hkeys : (S.image (Prod.fst : Reentry.Core k → Fin (Event.width k))).card ≤
        Event.width k - 1 := by
      have hsub : S.image (Prod.fst : Reentry.Core k → Fin (Event.width k)) ⊆
          (univ : Finset (Fin (Event.width k))).erase z.1 := by
        intro a ha
        obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
        refine mem_erase.mpr ⟨fun heq => ?_, mem_univ _⟩
        have hne := (hH.2.2 x hx).1
        apply hne
        apply Fin.ext
        have hx0 : ((Reentry.routeOf k x).site 0).val = x.1.val := rfl
        have hz0 : ((fromRoute (Reentry.coreWord k z)).site 0).val = z.1.val := rfl
        rw [hx0, hz0, heq]
      calc _ ≤ _ := card_le_card hsub
        _ = Event.width k - 1 := by
          rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    have h1 := key _ Prod.fst (Event.width k - 1) 0 hkeys
    simpa only [minHistoryMass] using h1
  | released a i rad mark =>
    have hav := hH.2.2.2.2.1
    have h1 := key Unit Reentry.blank 1 (4 * a + i + 1) hone
    have h1' : (S.card : ℚ≥0) ≤ minSparseMass (Reentry.routeOf k) Reentry.blank S (4 * a + i + 1) := by
      simpa only [Nat.cast_one, one_mul] using h1
    have hpos : 0 < Paired.prepaid rad mark := by
      exact_mod_cast Paired.prepaidPos hav
    have hp : (1 : ℚ≥0) ≤ (Paired.prepaid rad mark : ℚ≥0) := by
      have h5 : (1 : ℕ) ≤ Paired.prepaid rad mark := hpos
      exact_mod_cast h5
    have h6 := h1'.trans (le_mul_of_one_le_left (by positivity) hp)
    simpa only [minHistoryMass] using h6

#print axioms historyCard
end
end Uniform2754.ChainDetailed.Product
