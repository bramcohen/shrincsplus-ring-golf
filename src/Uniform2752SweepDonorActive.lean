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
  Fintype.ofEquiv (Fin 5 ⊕ Fin 260)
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

/-- Verify that the sum of `w^p` over all 260 small markers equals `totalSmallPow p` for `p = 1..4`. -/
private theorem smallWeightList_pow_eq :
    ∀ p ∈ ({1, 2, 3, 4} : Finset ℕ),
      (∑ i : Fin 260, (smallWeightList.getD i.val 1) ^ p) = totalSmallPow p := by
  decide +kernel

/-- Verify that every element of `smallWeightList` is in `smallWeights`. -/
private theorem smallWeightList_mem :
    ∀ i : Fin 260, smallWeightList.getD i.val 1 ∈ smallWeights := by
  decide +kernel

/-- Verify that the multiplicity of each small weight `w` in `smallWeightList` matches its limit. -/
private theorem smallWeightList_count :
    ∀ w ∈ smallWeights,
      (univ.filter fun i : Fin 260 => smallWeightList.getD i.val 1 = w).card =
        match w with
        | 1 => 2 | 2 => 129 | 4 => 65 | 8 => 33 | 16 => 17 | 32 => 9 | _ => 5 := by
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

private theorem weightIdx_small_getD (w : ℕ) (hw : w ∈ smallWeights) :
    smallWeights.getD (SweepTransfer.weightIdx w) 1 = w ∧ SweepTransfer.weightIdx w < 7 := by
  simp only [smallWeights, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem one_getD_match (one : List ℕ) (w : ℕ) (hw : w ∈ smallWeights) :
    (match w with
      | 1 => one.getD 0 0 | 2 => one.getD 1 0 | 4 => one.getD 2 0
      | 8 => one.getD 3 0 | 16 => one.getD 4 0 | 32 => one.getD 5 0
      | _ => one.getD 6 0) = one.getD (SweepTransfer.weightIdx w) 0 := by
  simp only [smallWeights, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem mem_smallMultisets_of_sorted (d : ℕ) (l : List ℕ)
    (hne : l ≠ []) (hlen : l.length ≤ d) (hsort : l.Pairwise (· ≤ ·))
    (hmem : ∀ w ∈ l, w ∈ smallWeights)
    (hcnt : ∀ w ∈ smallWeights, (l.filter (· == w)).length ≤
      match w with | 1 => 2 | 2 => 129 | 4 => 65 | 8 => 33 | 16 => 17 | 32 => 9 | _ => 5) :
    l ∈ smallMultisets d := by
  induction d generalizing l with
  | zero =>
    have : l = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    exact (hne this).elim
  | succ d ih =>
    by_cases hlen' : l.length ≤ d
    · cases d with
      | zero =>
        have : l = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen')
        exact (hne this).elim
      | succ d' =>
        exact List.mem_append_left _ (ih l hne hlen' hsort hmem hcnt)
    · have heq : l.length = d + 1 := by omega
      cases d with
      | zero =>
        rcases l with _ | ⟨w, _ | _⟩
        · exact (hne rfl).elim
        · exact List.mem_map.mpr ⟨w, hmem w (by simp), rfl⟩
        · simp at heq
      | succ d' =>
        -- Split `l = init ++ [last]`
        have hlne : l ≠ [] := hne
        let init := l.dropLast
        let last := l.getLast hlne
        have hsplit : l = init ++ [last] := (List.dropLast_append_getLast hlne).symm
        have hinit_len : init.length = d' + 1 := by
          have := congrArg List.length hsplit
          simp only [List.length_append, List.length_singleton] at this
          omega
        have hinit_ne : init ≠ [] := by intro h; simp [h] at hinit_len
        have hinit_sort : init.Pairwise (· ≤ ·) := by
          rw [hsplit] at hsort
          exact (List.pairwise_append.mp hsort).1
        have hinit_mem : ∀ w ∈ init, w ∈ smallWeights := fun w hw =>
          hmem w (by rw [hsplit]; exact List.mem_append_left _ hw)
        have hinit_cnt : ∀ w ∈ smallWeights, (init.filter (· == w)).length ≤
            match w with | 1 => 2 | 2 => 129 | 4 => 65 | 8 => 33 | 16 => 17 | 32 => 9 | _ => 5 := by
          intro w hw
          have hle := hcnt w hw
          rw [hsplit, List.filter_append, List.length_append] at hle
          omega
        have hinit_in : init ∈ smallMultisets (d' + 1) :=
          ih init hinit_ne hinit_len.le hinit_sort hinit_mem hinit_cnt
        refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨init, hinit_in, ?_⟩)
        refine List.mem_filterMap.mpr ⟨last, ?_, ?_⟩
        · refine List.mem_filter.mpr ⟨hmem last (by rw [hsplit]; simp), decide_eq_true ?_⟩
          rw [hsplit] at hsort
          have hall := (List.pairwise_append.mp hsort).2.2
          have hgl : init.getLastD 1 ∈ init := by
            rw [List.getLastD_eq_getLast_of_ne_nil hinit_ne]
            exact List.getLast_mem hinit_ne
          exact hall (init.getLastD 1) hgl last (by simp)
        · have hlt : (init.filter (· == last)).length <
              match last with | 1 => 2 | 2 => 129 | 4 => 65 | 8 => 33 | 16 => 17 | 32 => 9 | _ => 5 := by
            have hle := hcnt last (hmem last (by rw [hsplit]; simp))
            rw [hsplit, List.filter_append, List.length_append] at hle
            simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.filter_nil,
              List.length_cons, List.length_nil] at hle
            omega
          simp only [hlt, ↓reduceIte, hsplit]

/-- Complete `Donor.active_acquire` discharge from `ratios_ok` (`checkRatioEntry`) and
`checkRootSelection` in the active (`0 < c`, `N < denom`) regime. -/
theorem activeRoot_select_of_cert
    (e : RootMarker → RootMarker → ℚ) (he : ∀ x y, 0 ≤ e x y)
    {r d c h rho88 M : ℕ} {A one rNum rDen : List ℕ}
    (hd1 : 1 ≤ d) (hd4 : d ≤ 4) (hc : 0 < c)
    (hlt : M + 5 * (r * 2048 ^ (d - 1) * c ^ d) < (2048 * c) ^ d)
    (hratio : checkRatioEntry r d M one rNum rDen = true)
    (hsel : checkRootSelection r d c h rho88 A M one rNum rDen = true)
    (P : RootMarker → ℚ) (hP : ∀ x, 0 ≤ P x)
    (hlocal : ∀ U, (activeRoot e he c d A rho88).coeff U ≠ 0 → ∀ x ∈ U, P x ≤ (r : ℚ) / 2048)
    (J : Finset RootMarker) :
    acquire (activeRoot e he c d A rho88).coeff P J ≤
      (activeRoot e he c d A rho88).H * ∏ x ∈ J, (activeRoot e he c d A rho88).a x := by
  -- Unpack `checkRatioEntry`
  unfold checkRatioEntry at hratio
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hratio
  obtain ⟨⟨hM_eq, hOne_eq⟩, hAll_ok⟩ := hratio
  -- Unpack `checkRootSelection_active_sound`
  obtain ⟨hM_pos, hSingle, hRounded, hScale, hIncome⟩ :=
    checkRootSelection_active_sound hc hlt hsel
  -- Evaluate `sweepMarkers.V (r : ℚ) d ∅ = (M : ℚ)`
  have hV_empty : sweepMarkers.V (r : ℚ) d ∅ = (M : ℚ) := by
    have hv := sweepMarkers_V_eq r d hd4 ∅ (empty_subset _)
    simp only [Finset.card_empty, pow_zero, one_mul, Finset.toList_empty, List.map_nil] at hv
    rw [← hv, hM_eq, Int.cast_natCast]
  -- Evaluate `sweepMarkers.V (r : ℚ) d {x} = (one.getD (weightIdx (rootMarkerWeight x)) 0 : ℚ)` for `x ∈ sweepSmall`
  have hV_single : ∀ x ∈ sweepSmall,
      sweepMarkers.V (r : ℚ) d {x} = (one.getD (SweepTransfer.weightIdx (rootMarkerWeight x)) 0 : ℚ) := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    have hw : rootMarkerWeight (.small i) ∈ smallWeights := smallWeightList_mem i
    obtain ⟨hget, hlt7⟩ := weightIdx_small_getD _ hw
    have h1 := of_decide_eq_true (List.all_eq_true.mp hOne_eq
      (SweepTransfer.weightIdx (rootMarkerWeight (.small i))) (List.mem_range.mpr hlt7))
    rw [hget] at h1
    have hv := sweepMarkers_V_eq r d hd4 {RootMarker.small i} (singleton_subset_iff.mpr hx)
    simp only [Finset.card_singleton, pow_one, Finset.toList_singleton, List.map_singleton] at hv
    rw [h1] at hv
    push_cast at hv
    linarith
  have hN_eq : sweepMarkers.N (r : ℚ) (c : ℚ) d =
      (M : ℚ) + 5 * ((r : ℚ) * 2048 ^ (d - 1) * (c : ℚ) ^ d) := by
    unfold Markers.N Markers.Y
    rw [hV_empty]
    ring
  -- Check `rDen[k-1] > 0` for `1 ≤ k ≤ d` using `[2, ..., 2]` of length `k`
  have hrDen_pos : ∀ k, 1 ≤ k → k ≤ d → 0 < rDen.getD (k - 1) 1 := by
    intro k hk1 hkd
    have hrep : List.replicate k 2 ∈ smallMultisets d := by
      refine mem_smallMultisets_of_sorted d (List.replicate k 2)
        (by intro h; have := congrArg List.length h; simp at this; omega)
        (by simp [hkd]) (List.pairwise_replicate.mpr (fun _ => le_rfl))
        (fun w hw => by rw [List.eq_of_mem_replicate hw]; decide) ?_
      intro w hw
      by_cases hw2 : w = 2
      · subst hw2; simp; omega
      · have : (List.replicate k 2).filter (· == w) = [] := by
          rw [List.filter_eq_nil_iff]
          intro a ha
          rw [List.eq_of_mem_replicate ha]
          simp [hw2]
        rw [this]; simp
    have hck := List.all_eq_true.mp hAll_ok (List.replicate k 2) hrep
    unfold checkOneRatio at hck
    simp only [List.length_replicate, Bool.and_eq_true, decide_eq_true_eq] at hck
    exact hck.1.1
  -- Apply `Donor.active_acquire`
  refine Donor.active_acquire sweepMarkers (r : ℚ) (c : ℚ) (2^23 : ℚ) (h : ℚ) d
    (fun x => (A.getD (SweepTransfer.weightIdx (rootMarkerWeight x)) 0 : ℚ))
    (fun k => (rNum.getD (k - 1) 0 : ℚ) / (rDen.getD (k - 1) 1 : ℚ))
    (by exact_mod_cast hc) (by positivity) (by positivity)
    (by rw [hN_eq]; positivity) (by rw [hV_empty]; exact hM_pos)
    (fun _ => by positivity) ?_ ?_ ?_ ?_ ?_
    (by omega) (by positivity) sweepBig_card sweepBig_disjoint_small
    (activeRoot e he c d A rho88) P hP (fun _ => le_rfl) hlocal ?_ (fun _ => le_rfl) J
  · -- `single`
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    have hwi : SweepTransfer.weightIdx (rootMarkerWeight (.big i)) = 7 := rfl
    rw [hN_eq, hwi]
    exact hSingle
  · -- `hv`
    intro x hx
    rw [hV_single x hx]
    positivity
  · -- `rounded`
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    have hlt7 := (weightIdx_small_getD _ (smallWeightList_mem i)).2
    rw [hV_single _ hx, hV_empty]
    exact hRounded _ hlt7
  · -- `scale`
    intro k hk1 hkd
    rw [hN_eq, hV_empty]
    rcases hScale k hk1 hkd with hok | h0
    · exact hok
    · exact absurd h0 (hrDen_pos k hk1 hkd).ne'
  · -- `ratio`
    intro T hne hT hTcard
    let l := T.toList.map rootMarkerWeight
    let ls := l.mergeSort (· ≤ ·)
    have hperm : l.Perm ls := (List.mergeSort_perm l (· ≤ ·)).symm
    have hls_in : ls ∈ smallMultisets d := by
      refine mem_smallMultisets_of_sorted d ls
        (by intro h0; have := hperm.length_eq; simp [l, h0] at this; exact hne.ne_empty (Finset.card_eq_zero.mp this))
        (by rw [← hperm.length_eq]; simp [l, hTcard])
        (List.pairwise_mergeSort' (· ≤ ·) l)
        (fun w hw => by
          have hw' := hperm.mem_iff.mpr hw
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw'
          obtain ⟨i, _, rfl⟩ := mem_image.mp (hT (Finset.mem_toList.mp hx))
          exact smallWeightList_mem i) ?_
      intro w hw
      have hfil : (ls.filter (· == w)).length = (l.filter (· == w)).length :=
        (hperm.symm.filter (· == w)).length_eq
      rw [hfil, ← smallWeightList_count w hw]
      have hsub_card : (T.filter fun x => rootMarkerWeight x = w).card ≤
          (univ.filter fun i : Fin 260 => smallWeightList.getD i.val 1 = w).card := by
        have hmap : (T.filter fun x => rootMarkerWeight x = w) ⊆
            (univ.filter fun i : Fin 260 => smallWeightList.getD i.val 1 = w).image RootMarker.small := by
          intro x hx
          obtain ⟨hxT, hxw⟩ := mem_filter.mp hx
          obtain ⟨i, _, rfl⟩ := mem_image.mp (hT hxT)
          exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hxw⟩, rfl⟩
        calc (T.filter fun x => rootMarkerWeight x = w).card
            ≤ ((univ.filter fun i : Fin 260 => smallWeightList.getD i.val 1 = w).image RootMarker.small).card :=
              card_le_card hmap
          _ = (univ.filter fun i : Fin 260 => smallWeightList.getD i.val 1 = w).card :=
              card_image_of_injective _ (fun _ _ h => RootMarker.small.inj h)
      have hlist_eq : (l.filter (· == w)).length = (T.filter fun x => rootMarkerWeight x = w).card := by
        simp only [l, List.filter_map, List.length_map]
        rw [← Finset.length_toList (T.filter fun x => rootMarkerWeight x = w)]
        have hp' : (T.toList.filter (fun x => (rootMarkerWeight x == w))).Perm
            (T.filter fun x => rootMarkerWeight x = w).toList := by
          refine (List.perm_ext_iff_of_nodup ((T.nodup_toList).filter _) (Finset.nodup_toList _)).mpr ?_
          intro x; simp [Finset.mem_toList]
        exact hp'.length_eq
      rw [hlist_eq]
      exact hsub_card
    have hck := List.all_eq_true.mp hAll_ok ls hls_in
    unfold checkOneRatio at hck
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hck
    obtain ⟨⟨hrd_pos, _⟩, hle_int⟩ := hck
    have hlen_eq : ls.length = T.card := by
      rw [← hperm.length_eq]; simp [l]
    have hchosen_eq : chosenInt r ls d = chosenInt r l d := chosenInt_perm r d hperm.symm
    have hV_T := sweepMarkers_V_eq r d hd4 T hT
    rw [← hchosen_eq] at hV_T
    have hprod_eq : ((ls.map fun w =>
        match w with
        | 1 => one.getD 0 0 | 2 => one.getD 1 0 | 4 => one.getD 2 0
        | 8 => one.getD 3 0 | 16 => one.getD 4 0 | 32 => one.getD 5 0
        | _ => one.getD 6 0).prod : ℚ) = ∏ x ∈ T, sweepMarkers.V (r : ℚ) d {x} := by
      have hp2 := (hperm.symm.map (fun w =>
        match w with
        | 1 => one.getD 0 0 | 2 => one.getD 1 0 | 4 => one.getD 2 0
        | 8 => one.getD 3 0 | 16 => one.getD 4 0 | 32 => one.getD 5 0
        | _ => one.getD 6 0)).prod_eq
      rw [hp2]
      simp only [l, List.map_map, Function.comp_def]
      have hcongr : (T.toList.map fun x =>
          match rootMarkerWeight x with
          | 1 => one.getD 0 0 | 2 => one.getD 1 0 | 4 => one.getD 2 0
          | 8 => one.getD 3 0 | 16 => one.getD 4 0 | 32 => one.getD 5 0
          | _ => one.getD 6 0) =
        T.toList.map (fun x => one.getD (SweepTransfer.weightIdx (rootMarkerWeight x)) 0) := by
        refine List.map_congr_left fun x hx => ?_
        obtain ⟨i, _, rfl⟩ := mem_image.mp (hT (Finset.mem_toList.mp hx))
        exact one_getD_match one _ (smallWeightList_mem i)
      rw [hcongr]
      push_cast
      rw [Finset.prod_toList]
      exact prod_congr rfl fun x hx => (hV_single x (hT hx)).symm
    have hle_q : (chosenInt r ls d : ℚ) * (rDen.getD (T.card - 1) 1 : ℚ) ≤
        (rNum.getD (T.card - 1) 0 : ℚ) * (∏ x ∈ T, sweepMarkers.V (r : ℚ) d {x}) * (2048 : ℚ) ^ T.card := by
      rw [← hprod_eq]
      rw [hlen_eq] at hle_int
      exact_mod_cast hle_int
    rw [hV_T] at hle_q
    rw [div_mul_eq_mul_div, le_div_iff₀ (by exact_mod_cast (by rwa [hlen_eq] at hrd_pos : 0 < rDen.getD (T.card - 1) 1))]
    have hpow_pos : (0 : ℚ) < (2048 : ℚ) ^ T.card := by positivity
    nlinarith
  · -- `income`
    rw [hN_eq]
    exact hIncome

end
#print axioms sweepBig_card
#print axioms sweepBig_disjoint_small
#print axioms sweepMarkers_V_eq
#print axioms chosenInt_perm
#print axioms activeRoot_select_of_cert
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepDonorActive
