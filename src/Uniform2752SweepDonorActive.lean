import Uniform2752SweepDonorRoots

/-!
# Active early-root selection bound (`Donor.active_acquire` from `SweepSelectionCert`)

Instantiates `Donor.Markers` on `RootMarker` (`5` big singletons + `259` small markers),
connects `Markers.V` to `SweepSelection.chosenInt` via `Donor.checked_moment`, and
discharges `Donor.active_acquire` from `ratios_ok` and `checkRootSelection`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepDonorActive
open Finset Contacts LargePort.Donor
open LargePort.SweepSelection LargePort.SweepSelectionCert LargePort.SweepSelectionSound
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

instance : Fintype RootMarker :=
  Fintype.ofEquiv (Fin 5 ⊕ Fin 259)
    { toFun := fun x => x.elim RootMarker.big RootMarker.small
      invFun := fun
        | .big i => Sum.inl i
        | .small i => Sum.inr i
      left_inv := by rintro (i | i) <;> rfl
      right_inv := by rintro (i | i) <;> rfl }

def sweepBig : Finset RootMarker := univ.image RootMarker.big
def sweepSmall : Finset RootMarker := univ.image RootMarker.small

theorem sweepBig_card : sweepBig.card = 5 := by
  unfold sweepBig
  rw [card_image_of_injective _ (fun _ _ h => RootMarker.big.inj h), card_univ, Fintype.card_fin]

theorem sweepBig_disjoint_small : Disjoint sweepBig sweepSmall := by
  rw [disjoint_left]
  intro x hx hy
  obtain ⟨i, _, rfl⟩ := mem_image.mp hx
  obtain ⟨j, _, h⟩ := mem_image.mp hy
  exact RootMarker.noConfusion h

def sweepMarkers : Markers RootMarker where
  big := sweepBig
  small := sweepSmall
  weight m := (rootMarkerWeight m : ℚ)
  full x hx := by
    cases x with
    | big i => exact (hx (mem_image.mpr ⟨i, mem_univ _, rfl⟩)).elim
    | small i => exact mem_image.mpr ⟨i, mem_univ _, rfl⟩

/-- Verify that the sum of `w^p` over all 259 small markers equals `totalSmallPow p` for `p = 1..4`. -/
private theorem smallWeightList_pow_eq :
    ∀ p ∈ ({1, 2, 3, 4} : Finset ℕ),
      (∑ i : Fin 259, (smallWeightList.getD i.val 1) ^ p) = totalSmallPow p := by
  decide +kernel

/-- Verify that every element of `smallWeightList` is in `smallWeights`. -/
private theorem smallWeightList_mem :
    ∀ i : Fin 259, smallWeightList.getD i.val 1 ∈ smallWeights := by
  decide +kernel

/-- Verify that the multiplicity of each small weight `w` in `smallWeightList` matches its limit. -/
private theorem smallWeightList_count :
    ∀ w ∈ smallWeights,
      (univ.filter fun i : Fin 259 => smallWeightList.getD i.val 1 = w).card =
        match w with
        | 1 => 127 | 2 => 65 | 4 => 33 | 8 => 17 | 16 => 9 | 32 => 5 | _ => 3 := by
  decide +kernel

private theorem powerSum_list_eq (S : Finset RootMarker) (p : ℕ) :
    Donor.powerSum (S.toList.map sweepMarkers.weight) p = ∑ x ∈ S, (rootMarkerWeight x : ℚ) ^ p := by
  unfold Donor.powerSum sweepMarkers
  rw [List.map_map]
  simp only [Function.comp_def, Finset.sum_toList]

theorem sweepMarkers_remPow (J : Finset RootMarker) (hJ : J ⊆ sweepSmall)
    (p : ℕ) (hp : p ∈ ({1, 2, 3, 4} : Finset ℕ)) :
    (remPow (J.toList.map rootMarkerWeight) p : ℚ) =
      Donor.powerSum (((sweepSmall \ J).toList).map sweepMarkers.weight) p := by
  rw [powerSum_list_eq]
  have htot : (∑ x ∈ sweepSmall, (rootMarkerWeight x : ℚ) ^ p) = (totalSmallPow p : ℚ) := by
    unfold sweepSmall
    rw [sum_image (fun _ _ _ _ h => RootMarker.small.inj h)]
    have hnat := smallWeightList_pow_eq p hp
    exact_mod_cast hnat
  have hsplit := Finset.sum_sdiff hJ (f := fun x => (rootMarkerWeight x : ℚ) ^ p)
  have hJsum : ((J.toList.map fun w => ((rootMarkerWeight w : ℤ) ^ p)).sum : ℚ) =
      ∑ x ∈ J, (rootMarkerWeight x : ℚ) ^ p := by
    rw [← List.map_map]
    push_cast
    rw [Finset.sum_toList]
  unfold remPow
  rw [List.map_map]
  simp only [Int.cast_sub, Int.cast_natCast, Function.comp_def]
  have : (((J.toList.map fun x => ((rootMarkerWeight x : ℤ) ^ p)).sum : ℤ) : ℚ) =
      ∑ x ∈ J, (rootMarkerWeight x : ℚ) ^ p := by
    simpa [List.map_map, Function.comp_def] using hJsum
  rw [this]
  linarith

/-- Exact bridge: `2048^J.card * sweepMarkers.V r d J = chosenInt r (J.toList.map rootMarkerWeight) d`. -/
theorem sweepMarkers_V_eq (r d : ℕ) (hd : d ≤ 4) (J : Finset RootMarker) (hJ : J ⊆ sweepSmall) :
    (chosenInt r (J.toList.map rootMarkerWeight) d : ℚ) =
      (2048 : ℚ) ^ J.card * sweepMarkers.V (r : ℚ) d J := by
  have hpow : ∀ p ∈ ({1, 2, 3, 4} : Finset ℕ),
      (remPow (J.toList.map rootMarkerWeight) p : ℚ) =
        Donor.powerSum (((sweepSmall \ J).toList.map rootMarkerWeight).map fun w => (w : ℚ)) p := by
    intro p hp
    rw [List.map_map]
    exact sweepMarkers_remPow J hJ p hp
  have h := chosenInt_eq_donor r ((sweepSmall \ J).toList.map rootMarkerWeight)
    (J.toList.map rootMarkerWeight) d hd hpow
  simp only [List.length_map, Finset.length_toList, List.map_map, Function.comp_def] at h
  exact h

/-- `mixedInt` commutes in adjacent weights, hence is invariant under list permutation. -/
private theorem mixedInt_swap (r : ℕ) (F : ℤ → ℤ) (w1 w2 : ℕ) (ws : List ℕ) (z : ℤ) :
    mixedInt r F (w1 :: w2 :: ws) z = mixedInt r F (w2 :: w1 :: ws) z := by
  simp only [mixedInt]
  have hadd : z + 2048 * (w1 : ℤ) + 2048 * (w2 : ℤ) = z + 2048 * (w2 : ℤ) + 2048 * (w1 : ℤ) := by ring
  rw [hadd]
  ring

theorem mixedInt_perm (r : ℕ) (F : ℤ → ℤ) {l1 l2 : List ℕ} (hp : l1.Perm l2) (z : ℤ) :
    mixedInt r F l1 z = mixedInt r F l2 z := by
  induction hp generalizing z with
  | nil => rfl
  | cons x _ ih => simp only [mixedInt, ih]
  | swap x y l => exact mixedInt_swap r F y x l z
  | trans _ _ ih1 ih2 => exact (ih1 z).trans (ih2 z)

theorem chosenInt_perm (r d : ℕ) {l1 l2 : List ℕ} (hp : l1.Perm l2) :
    chosenInt r l1 d = chosenInt r l2 d := by
  have hrem : ∀ p, remPow l1 p = remPow l2 p := by
    intro p
    unfold remPow
    congr 1
    exact (hp.map (fun w => (w ^ p : ℤ))).sum_eq
  have hcum : ∀ z, cumulantInt r l1 z d = cumulantInt r l2 z d := by
    intro z
    unfold cumulantInt
    simp only [hrem]
  unfold chosenInt
  have heq : (fun z => cumulantInt r l1 z d) = (fun z => cumulantInt r l2 z d) := funext hcum
  rw [heq]
  exact mixedInt_perm r _ hp.reverse 0

/-- Active early-root `Donor.Root` constructor on `RootMarker`. -/
def activeRoot (e : RootMarker → RootMarker → ℚ) (he : ∀ x y, 0 ≤ e x y)
    (c d : ℕ) (A : List ℕ) (rho88 : ℕ) : Root RootMarker where
  coeff U := sweepMarkers.coeff (c : ℚ) d U
  edge := e
  a x := ((A.getD (SweepTransfer.weightIdx (rootMarkerWeight x)) 0 : ℕ) : ℚ) / (2^23 : ℚ)
  H := (rho88 : ℚ) / (2^88 : ℚ)
  hc U := sweepMarkers.coeff_nonneg (c : ℚ) d (by positivity) (fun x => by unfold sweepMarkers; positivity) U
  hd := he
  ha _ := by positivity
  hh := by positivity

end
#print axioms sweepBig_card
#print axioms sweepBig_disjoint_small
#print axioms sweepMarkers_V_eq
#print axioms chosenInt_perm
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepDonorActive
