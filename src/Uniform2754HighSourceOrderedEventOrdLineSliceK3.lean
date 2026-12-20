import Uniform2754HighSourceOrderedEventOrdLineStage1K3
import Uniform2754HighSourceOrderedEventOrdRunsOfSum
import Uniform2754HighSourceOrderedEventOrdRunsOfAdm
import Uniform2754HighSourceOrderedEventOrdChainKids
/-!
Stage 1 of the K3 certificate on a slice (danieljperry-c1).  Additive, new names.  No `sorry`.  No blanket Mathlib
import.  Imports OrdLineStage1K3 and Amine's OrdRunsOfSum (`exists_start`, `runsOf_sum`, `sum_runLen_starts`,
`card_image_cc`, `image_cc_ne_univ`), OrdRunsOfAdm (`runsOfZ_length`, `runsOfZ_allGe_one`), OrdChainKids
(`chain_kids_interval`, with `cc_step`, `cc_inj`, `mem_kids`).

`kids_card_le_interval` : the kids of a run of `n` consecutive chain values are at most `n + 1` (no restriction on
`n`: the chain values of the kids lie in a set of `n + 1` values).  `two_le_kids_card` : a nonempty slice has at least
two kids.  `kids_card_le_runs` : `card (kids S) <= card S + (number of runs)`, by `exists_start` and the union bound.
`one_le_runs_length`, `runs_length_le_sum` : a nonempty slice has at least one run and `runs <= card S`.

`stage1_slice_K3s10`, `stage1_slice_K3s16` : for a nonempty, not full slice `S` with runs `l`, at most two root kids,
none a kid of `S` and none adjacent to a heavy site (chain coordinates), a small heavy set (`7 card < 2049`), and
activities at most `a_K` at the heavy sites and at most `a_B` elsewhere, some cut `c` has

  6 * cutB u act c <= 6 ^ l.length * kappa_s ^ l.sum  (= listPot 6 kappa_s l, the run part of Phi_s (S)).

This is the K0 upper side of the one-date step for such slices; the wiring into `sliceStep_K0` (activities from
`siteAct`, `splitE >= 1`, `xiW >= 1`, casts) follows.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

/-! ### The kid set of a slice: at most `card S + runs` elements, at least `2` -/

/-- The kids of a run of `n` consecutive chain values are at most `n + 1` (their chain values lie in a set of
`n + 1` values; no restriction on `n`). -/
theorem kids_card_le_interval {Y : Finset Site} {a : ZMod 2049} {n : ℕ}
    (hY : ∀ y ∈ Y, ∃ t : ℕ, t < n ∧ cc y = a + (t : ZMod 2049)) : (kids Y).card ≤ n + 1 := by
  classical
  have hsub : (kids Y).image cc ⊆ (Finset.range (n + 1)).image (fun s : ℕ => 2 * a + 2 * (s : ZMod 2049) - 2) := by
    intro w hw
    rw [Finset.mem_image] at hw
    obtain ⟨z, hz, rfl⟩ := hw
    obtain ⟨s, hs, hcz⟩ := chain_kids_interval hY z hz
    rw [Finset.mem_image]
    exact ⟨s, Finset.mem_range.2 (by omega), hcz.symm⟩
  calc (kids Y).card = ((kids Y).image cc).card :=
        (Finset.card_image_of_injective _ (fun _ _ h => cc_inj h)).symm
    _ ≤ ((Finset.range (n + 1)).image (fun s : ℕ => 2 * a + 2 * (s : ZMod 2049) - 2)).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.range (n + 1)).card := Finset.card_image_le
    _ = n + 1 := Finset.card_range _

theorem two_le_kids_card {S : Finset Site} (hne : S.Nonempty) : 2 ≤ (kids S).card := by
  classical
  obtain ⟨y, hy⟩ := hne
  have h1 : step y true ∈ kids S := (mem_kids S _).2 ⟨y, hy, true, rfl⟩
  have h2 : step y false ∈ kids S := (mem_kids S _).2 ⟨y, hy, false, rfl⟩
  have hne : step y true ≠ step y false := by
    intro h
    have e := congrArg cc h
    rw [cc_step, cc_step] at e
    simp only [Bool.toNat_true, Bool.toNat_false, Nat.cast_one, Nat.cast_zero, mul_one, mul_zero, sub_zero] at e
    have h2 : (2 : ZMod 2049) ≠ 0 := by decide
    apply h2
    linear_combination (-1 : ZMod 2049) * e
  have hsub : ({step y true, step y false} : Finset Site) ⊆ kids S := by
    intro z hz
    rw [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact h1
    · exact h2
  calc 2 = ({step y true, step y false} : Finset Site).card := (Finset.card_pair hne).symm
    _ ≤ (kids S).card := Finset.card_le_card hsub

/-- The kids of a slice are at most `card S + (number of runs)`: every site lies in a run (`exists_start`), a run of
length `n` has at most `n + 1` kids. -/
theorem kids_card_le_runs {S : Finset Site} (h : ¬ IsFull S) {l : List ℕ} (hl : runsOf S = some l) :
    (kids S).card ≤ S.card + l.length := by
  classical
  have hPne : S.image cc ≠ Finset.univ := image_cc_ne_univ h
  have hl' : l = runsOfZ (S.image cc) := by
    rw [runsOf_of_not_full h] at hl
    exact (Option.some.inj hl).symm
  have hcover : kids S ⊆ (startsOf (S.image cc)).biUnion
      (fun c => kids (S.filter (fun y => ∃ i : ℕ, i < runLen (S.image cc) c ∧ cc y = c + (i : ZMod 2049)))) := by
    intro z hz
    rw [mem_kids] at hz
    obtain ⟨y, hy, b, rfl⟩ := hz
    have hyP : cc y ∈ S.image cc := Finset.mem_image_of_mem cc hy
    obtain ⟨c, hc, i, hi, hci⟩ := exists_start hPne hyP
    rw [Finset.mem_biUnion]
    refine ⟨c, hc, ?_⟩
    rw [mem_kids]
    exact ⟨y, Finset.mem_filter.2 ⟨hy, i, hi, hci.symm⟩, b, rfl⟩
  calc (kids S).card ≤ _ := Finset.card_le_card hcover
    _ ≤ ∑ c ∈ startsOf (S.image cc),
        (kids (S.filter (fun y => ∃ i : ℕ, i < runLen (S.image cc) c ∧ cc y = c + (i : ZMod 2049)))).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ c ∈ startsOf (S.image cc), (runLen (S.image cc) c + 1) := by
        apply Finset.sum_le_sum
        intro c _
        apply kids_card_le_interval
        intro y hy
        exact (Finset.mem_filter.1 hy).2
    _ = S.card + l.length := by
        rw [Finset.sum_add_distrib, sum_runLen_starts hPne, card_image_cc, Finset.sum_const, smul_eq_mul, mul_one, hl',
          runsOfZ_length]

theorem one_le_runs_length {S : Finset Site} (hne : S.Nonempty) (h : ¬ IsFull S) {l : List ℕ}
    (hl : runsOf S = some l) : 1 ≤ l.length := by
  have hPne : S.image cc ≠ Finset.univ := image_cc_ne_univ h
  have hl' : l = runsOfZ (S.image cc) := by
    rw [runsOf_of_not_full h] at hl
    exact (Option.some.inj hl).symm
  obtain ⟨y, hy⟩ := hne
  obtain ⟨c, hc, _⟩ := exists_start hPne (Finset.mem_image_of_mem cc hy)
  rw [hl', runsOfZ_length]
  exact Finset.card_pos.2 ⟨c, hc⟩

theorem length_le_sum_of_allGe_one : ∀ l : List ℕ, AllGe 1 l → l.length ≤ l.sum
  | [], _ => le_refl 0
  | n :: l, h => by
    simp only [List.length_cons, List.sum_cons]
    have h1 := h n (List.mem_cons_self ..)
    have := length_le_sum_of_allGe_one l (fun m hm => h m (List.mem_cons_of_mem n hm))
    omega

theorem runs_length_le_sum {S : Finset Site} (h : ¬ IsFull S) {l : List ℕ} (hl : runsOf S = some l) :
    l.length ≤ l.sum := by
  have hl' : l = runsOfZ (S.image cc) := by
    rw [runsOf_of_not_full h] at hl
    exact (Option.some.inj hl).symm
  rw [hl']
  exact length_le_sum_of_allGe_one _ (runsOfZ_allGe_one _)

/-! ### Stage 1 on a slice -/

/-- Stage 1 on a slice, s10: `S` a nonempty, not full slice with runs `l`, at most two root kids, none of them a kid of
`S` and none adjacent (in chain coordinates) to a heavy site, a small heavy set, activities at most `a_K` at the heavy
sites and at most `a_B` elsewhere.  Some cut `c` has `6 cutB <= 6 ^ (runs) * kappa_10 ^ (card S)`, the run part of
`Phi_s (S)` (`listPot 6 kappa_10 l = 6 ^ l.length * kappa_10 ^ l.sum`). -/
theorem stage1_slice_K3s10 (S : Finset Site) (hne : S.Nonempty) (hfull : ¬ IsFull S) (l : List ℕ)
    (hl : runsOf S = some l) (rootKid : Finset Site) (hrk : rootKid.card ≤ 2) (hdis : Disjoint rootKid (kids S))
    (hiso : ∀ r ∈ rootKid, ∀ z ∈ kids S ∪ rootKid, cc z ≠ cc r + 1 ∧ cc z ≠ cc r - 1)
    (hH : 7 * (kids S ∪ rootKid).card < 2049) {act : ZMod 2049 → ℚ} (hact : ∀ v, 0 ≤ act v)
    (hhv : ∀ z ∈ kids S ∪ rootKid, act (cc z) ≤ 132021973 / 25000000)
    (hbg : ∀ v, (∀ z ∈ kids S ∪ rootKid, cc z ≠ v) → act v ≤ 4031 / 250000000) :
    ∃ c : ZMod 2049, 6 * cutB (8628 / 100000) act c ≤ 6 ^ l.length * kapK10 ^ l.sum := by
  classical
  have hinj : Function.Injective cc := fun _ _ h => cc_inj h
  have hsub : rootKid.image cc ⊆ (kids S ∪ rootKid).image cc :=
    Finset.image_subset_image Finset.subset_union_right
  have hcardH : ((kids S ∪ rootKid).image cc).card = (kids S ∪ rootKid).card :=
    Finset.card_image_of_injective _ hinj
  have hcardRt : (rootKid.image cc).card = rootKid.card := Finset.card_image_of_injective _ hinj
  have hunion : (kids S ∪ rootKid).card = (kids S).card + rootKid.card := by
    rw [Finset.card_union_of_disjoint hdis.symm]
  refine stage1_K3s10 hact ((kids S ∪ rootKid).image cc) (rootKid.image cc) hsub ?_ (by rw [hcardH]; exact hH)
    l.sum l.length ?_ ?_ (one_le_runs_length hne hfull hl) (runs_length_le_sum hfull hl) (by rw [hcardRt]; exact hrk)
    ?_ ?_
  · intro r' hr'
    rw [Finset.mem_image] at hr'
    obtain ⟨r, hr, rfl⟩ := hr'
    constructor
    · intro hmem
      rw [Finset.mem_image] at hmem
      obtain ⟨z, hz, hzr⟩ := hmem
      exact (hiso r hr z hz).1 hzr
    · intro hmem
      rw [Finset.mem_image] at hmem
      obtain ⟨z, hz, hzr⟩ := hmem
      exact (hiso r hr z hz).2 hzr
  · rw [hcardH, hunion, hcardRt, runsOf_sum hfull hl]
    have := kids_card_le_runs hfull hl
    omega
  · rw [hcardH, hunion, hcardRt]
    have := two_le_kids_card hne
    omega
  · intro v hv
    rw [Finset.mem_image] at hv
    obtain ⟨z, hz, rfl⟩ := hv
    exact hhv z hz
  · intro v hv
    apply hbg
    intro z hz hzv
    exact hv (Finset.mem_image.2 ⟨z, hz, hzv⟩)

/-- Stage 1 on a slice, s16: `S` a nonempty, not full slice with runs `l`, at most two root kids, none of them a kid of
`S` and none adjacent (in chain coordinates) to a heavy site, a small heavy set, activities at most `a_K` at the heavy
sites and at most `a_B` elsewhere.  Some cut `c` has `6 cutB <= 6 ^ (runs) * kappa_16 ^ (card S)`, the run part of
`Phi_s (S)` (`listPot 6 kappa_16 l = 6 ^ l.length * kappa_16 ^ l.sum`). -/
theorem stage1_slice_K3s16 (S : Finset Site) (hne : S.Nonempty) (hfull : ¬ IsFull S) (l : List ℕ)
    (hl : runsOf S = some l) (rootKid : Finset Site) (hrk : rootKid.card ≤ 2) (hdis : Disjoint rootKid (kids S))
    (hiso : ∀ r ∈ rootKid, ∀ z ∈ kids S ∪ rootKid, cc z ≠ cc r + 1 ∧ cc z ≠ cc r - 1)
    (hH : 7 * (kids S ∪ rootKid).card < 2049) {act : ZMod 2049 → ℚ} (hact : ∀ v, 0 ≤ act v)
    (hhv : ∀ z ∈ kids S ∪ rootKid, act (cc z) ≤ 22925147 / 5000000)
    (hbg : ∀ v, (∀ z ∈ kids S ∪ rootKid, cc z ≠ v) → act v ≤ 1 / 5000000) :
    ∃ c : ZMod 2049, 6 * cutB (8628 / 100000) act c ≤ 6 ^ l.length * kapK16 ^ l.sum := by
  classical
  have hinj : Function.Injective cc := fun _ _ h => cc_inj h
  have hsub : rootKid.image cc ⊆ (kids S ∪ rootKid).image cc :=
    Finset.image_subset_image Finset.subset_union_right
  have hcardH : ((kids S ∪ rootKid).image cc).card = (kids S ∪ rootKid).card :=
    Finset.card_image_of_injective _ hinj
  have hcardRt : (rootKid.image cc).card = rootKid.card := Finset.card_image_of_injective _ hinj
  have hunion : (kids S ∪ rootKid).card = (kids S).card + rootKid.card := by
    rw [Finset.card_union_of_disjoint hdis.symm]
  refine stage1_K3s16 hact ((kids S ∪ rootKid).image cc) (rootKid.image cc) hsub ?_ (by rw [hcardH]; exact hH)
    l.sum l.length ?_ ?_ (one_le_runs_length hne hfull hl) (runs_length_le_sum hfull hl) (by rw [hcardRt]; exact hrk)
    ?_ ?_
  · intro r' hr'
    rw [Finset.mem_image] at hr'
    obtain ⟨r, hr, rfl⟩ := hr'
    constructor
    · intro hmem
      rw [Finset.mem_image] at hmem
      obtain ⟨z, hz, hzr⟩ := hmem
      exact (hiso r hr z hz).1 hzr
    · intro hmem
      rw [Finset.mem_image] at hmem
      obtain ⟨z, hz, hzr⟩ := hmem
      exact (hiso r hr z hz).2 hzr
  · rw [hcardH, hunion, hcardRt, runsOf_sum hfull hl]
    have := kids_card_le_runs hfull hl
    omega
  · rw [hcardH, hunion, hcardRt]
    have := two_le_kids_card hne
    omega
  · intro v hv
    rw [Finset.mem_image] at hv
    obtain ⟨z, hz, rfl⟩ := hv
    exact hhv z hz
  · intro v hv
    apply hbg
    intro z hz hzv
    exact hv (Finset.mem_image.2 ⟨z, hz, hzv⟩)

#print axioms kids_card_le_interval
#print axioms two_le_kids_card
#print axioms kids_card_le_runs
#print axioms one_le_runs_length
#print axioms runs_length_le_sum
#print axioms stage1_slice_K3s10
#print axioms stage1_slice_K3s16

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
