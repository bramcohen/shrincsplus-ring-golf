import BellmanEnvelope2752
import Uniform2752InteriorBandSieveUpperRef

/-! Coordinate bounds for the sieve fold. See SievePotentialBridge2752. -/
namespace Uniform2752InteriorBandSieveUpperRef
open Uniform2752InteriorBandSieveBinsRef
set_option autoImplicit false

private theorem vmax_coord {a b : List Nat} {j u : Nat}
    (ha : a.getD j 0 ≤ u) (hb : b.getD j 0 ≤ u) :
    (vmax a b).getD j 0 ≤ u := by
  simp only [vmax, List.getD_eq_getElem?_getD, List.getElem?_zipWith] at *
  cases ea : a[j]? <;> cases eb : b[j]? <;> simp [ea, eb] at ha hb ⊢ <;> first | exact ⟨ha, hb⟩ | exact max_le ha hb | omega

private theorem zero_coord (n j : Nat) : (List.replicate n 0).getD j 0 = 0 := by
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ]
    cases j with
    | zero => rfl
    | succ j => exact ih j

private theorem profile_fold (i j u : Nat) (xs : List (Nat × Tail)) (acc : List Nat)
    (init : acc.getD j 0 ≤ u)
    (le : ∀ e ∈ xs, (levels i e.2).getD j 0 ≤ u) :
    (xs.foldl (fun v e => vmax v (levels i e.2)) acc).getD j 0 ≤ u := by
  induction xs generalizing acc with
  | nil => exact init
  | cons e xs ih =>
    exact ih _ (vmax_coord init (le e (List.mem_cons_self ..)))
      (fun x hx => le x (List.mem_cons_of_mem _ hx))

theorem bestAt_le_potential (i j n low : Nat) (P : List (Nat × Tail))
    (E : Nat → Nat)
    (pay : ∀ e ∈ P, (levels i e.2).getD j 0 ≤ E e.1)
    (carry : ∀ e ∈ P, low ≤ e.1 → E e.1 ≤ E low) :
    (bestAt i P low n).getD j 0 ≤ E low := by
  unfold bestAt
  apply profile_fold
  · rw [zero_coord]
    exact Nat.zero_le _
  · intro e he
    obtain ⟨mem, h⟩ := List.mem_filter.mp he
    exact (pay e mem).trans (carry e mem (of_decide_eq_true h))

private theorem sum_bound {f g : Nat → Nat} {xs : List Nat}
    (h : ∀ k ∈ xs, f k ≤ g k) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact le_rfl
  | cons k xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h k (List.mem_cons_self ..))
      (ih fun v hv => h v (List.mem_cons_of_mem _ hv))

def partialPotential (q r : Nat) (caps : List Nat) (i col : Nat)
    (E : Nat → Nat → Nat → Nat) : Nat :=
  ((List.range 34).map fun M => ((List.range 3).map fun eta =>
    let P := profilesFor q r caps M eta
    if P.isEmpty then 0 else
    ((List.range 129).map fun low => E M eta low * bins i M eta low col).sum).sum).sum

theorem partialRef_le_potential (q r : Nat) (caps : List Nat) (i j col : Nat)
    (hi : i ≠ 0) (E : Nat → Nat → Nat → Nat)
    (pay : ∀ M < 34, ∀ eta < 3, ∀ e ∈ profilesFor q r caps M eta,
      (levels i e.2).getD j 0 ≤ E M eta e.1)
    (carry : ∀ M < 34, ∀ eta < 3, ∀ low < 129,
      ∀ e ∈ profilesFor q r caps M eta, low ≤ e.1 → E M eta e.1 ≤ E M eta low) :
    partialRef q r caps i j col ≤ partialPotential q r caps i col E := by
  unfold partialRef partialPotential
  refine sum_bound fun M hM => sum_bound fun eta he => ?_
  simp only [if_neg hi]
  by_cases empty : (profilesFor q r caps M eta).isEmpty = true
  · simp only [if_pos empty, le_refl]
  simp only [if_neg empty]
  refine sum_bound fun low hl => Nat.mul_le_mul_right _ ?_
  exact bestAt_le_potential i j _ low _ (E M eta)
    (pay M (List.mem_range.mp hM) eta (List.mem_range.mp he))
    (carry M (List.mem_range.mp hM) eta (List.mem_range.mp he) low (List.mem_range.mp hl))

private theorem gap_bound {q r M eta : Nat} {caps : List Nat} {e : Nat × Tail}
    (he : e ∈ profilesFor q r caps M eta) : e.1 < 129 := by
  unfold profilesFor at he
  split at he
  · simp at he
  obtain ⟨g, hg, hx⟩ := List.mem_filterMap.mp he
  have bound : g < 129 :=
    List.mem_range.mp (List.mem_filter.mp (List.mem_reverse.mp hg)).1
  split at hx
  · contradiction
  obtain ⟨t, _, ht⟩ := Option.map_eq_some_iff.mp hx
  subst e
  exact bound

private theorem carry_bound (E : Nat → Nat)
    (step : ∀ g < 128, E (g + 1) ≤ E g)
    (low g : Nat) (bound : g < 129) (h : low ≤ g) : E g ≤ E low := by
  induction g with
  | zero =>
    have : low = 0 := by omega
    subst low
    exact le_rfl
  | succ g ih =>
    by_cases eq : low = g + 1
    · rw [eq]
    exact (step g (by omega)).trans (ih (by omega) (by omega))

def mainPotential (q r : Nat) (caps : List Nat) (h col : Nat)
    (E : Nat → Nat → Nat → Nat → Nat) : Nat :=
  ((List.range (1 + min q 33)).map fun i =>
    if min i CUT ≤ h then
      ceildiv (if i = 0 then partialRef q r caps i (h - min i CUT) col
        else partialPotential q r caps i col (E i)) (FAR * NEAR * T ^ i)
    else 0).sum

theorem mainH_le_potential (q r : Nat) (caps : List Nat) (h col : Nat)
    (E : Nat → Nat → Nat → Nat → Nat)
    (pay : ∀ i ∈ List.range (1 + min q 33), i ≠ 0 → min i CUT ≤ h →
      ∀ M < 34, ∀ eta < 3, ∀ e ∈ profilesFor q r caps M eta,
      (levels i e.2).getD (h - min i CUT) 0 ≤ E i M eta e.1)
    (step : ∀ i ∈ List.range (1 + min q 33), i ≠ 0 → min i CUT ≤ h →
      ∀ M < 34, ∀ eta < 3, ∀ g < 128, E i M eta (g + 1) ≤ E i M eta g) :
    mainH q r caps h col ≤ mainPotential q r caps h col E := by
  unfold mainH mainPotential
  refine sum_bound fun i hi => ?_
  by_cases active : min i CUT ≤ h
  · simp only [if_pos active]
    by_cases zero : i = 0
    · simp only [if_pos zero, le_refl]
    simp only [if_neg zero]
    unfold ceildiv
    apply Nat.div_le_div_right
    apply Nat.sub_le_sub_right
    apply Nat.add_le_add_right
    apply partialRef_le_potential _ _ _ _ _ _ zero _ (pay i hi zero active)
    intro M hM eta he low _ e mem ge
    exact carry_bound _ (step i hi zero active M hM eta he) low e.1 (gap_bound mem) ge
  · simp only [if_neg active, le_refl]

/-! Shared checker specialization. See SieveCheckedRows2752. -/
open BellmanEnvelope2752

def gapTicks (E : Nat → Nat) (k : Nat) : Nat := E (128 - k)

def gapChoices (i j : Nat) (P : List (Nat × Tail)) (g : Nat) : List Choice :=
  (if g < 128 then [Choice.carry (128 - (g + 1))] else []) ++
    (P.filter fun e => decide (e.1 = g)).map fun e =>
      Choice.terminal ((levels i e.2).getD j 0 : ℚ)

private theorem gap_decode (E : Nat → Nat) {g : Nat} (hg : g < 129) :
    decode 1 (gapTicks E) (128 - g) = (E g : ℚ) := by
  simp [decode, gapTicks, show 128 - (128 - g) = g by omega]

private theorem gap_option {E : Nat → Nat} {g : Nat} {cs : List Choice} {c : Choice}
    (hg : g < 129) (ok : checkRow 1 (gapTicks E) (128 - g) cs = true)
    (hc : c ∈ cs) : c.value (decode 1 (gapTicks E)) ≤ (E g : ℚ) := by
  unfold checkRow at ok
  rw [← gap_decode E hg]
  exact (checkChoice_sound (List.all_eq_true.mp ok c hc)).2

theorem mainH_le_checked (q r : Nat) (caps : List Nat) (h col : Nat)
    (E : Nat → Nat → Nat → Nat → Nat)
    (rows : ∀ i ∈ List.range (1 + min q 33), i ≠ 0 → min i CUT ≤ h →
      ∀ M < 34, ∀ eta < 3, ∀ g < 129,
      checkRow 1 (gapTicks (E i M eta)) (128 - g)
        (gapChoices i (h - min i CUT) (profilesFor q r caps M eta) g) = true) :
    mainH q r caps h col ≤ mainPotential q r caps h col E := by
  apply mainH_le_potential
  · intro i hi pos active M hm eta he e mem
    have hg := gap_bound mem
    have ok := rows i hi pos active M hm eta he e.1 hg
    have upper := gap_option (c := Choice.terminal
        ((levels i e.2).getD (h - min i CUT) 0 : ℚ)) hg ok (by
      unfold gapChoices
      apply List.mem_append.mpr
      right
      exact List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨mem, by simp⟩, rfl⟩)
    simp only [Choice.value, Choice.terminal, termsValue, add_zero] at upper
    exact Nat.cast_le.mp upper
  · intro i hi pos active M hm eta he g hg
    have bound : g < 129 := by omega
    have ok := rows i hi pos active M hm eta he g bound
    have upper := gap_option (c := Choice.carry (128 - (g + 1))) bound ok (by
      unfold gapChoices
      apply List.mem_append.mpr
      left
      simp [hg])
    have nextGap : g + 1 < 129 := by omega
    simp only [Choice.value, Choice.carry, termsValue, one_mul, add_zero, zero_add,
      gap_decode (E i M eta) nextGap] at upper
    exact Nat.cast_le.mp upper

#print axioms mainH_le_checked
#print axioms mainH_le_potential
#print axioms bestAt_le_potential
#print axioms partialRef_le_potential
end Uniform2752InteriorBandSieveUpperRef
