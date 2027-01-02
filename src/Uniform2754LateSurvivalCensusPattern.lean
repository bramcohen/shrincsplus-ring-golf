import Uniform2754LateSurvivalPattern
/-!
The census as an explicit product-form sum over release patterns (danieljperry-c1, survival
route, step 2c of `Uniform2754LateSurvivalKernelPlan.md`).

`censusPattern`: for every profile `p`,

  `census k hn hj p ≤ unitCap k * avg_x ∑ D ∈ validPats n j with D.label j = p,`
  `    (∏ i, probability (laneEv k x j (D i))) * D.cost`.

The sum is over the explicit finite family `validPats n j` (each lane `unused`, `follow`, or
`gone r d` with `1 ≤ r ≤ j + 1`, `-4 ≤ d ≤ 4`); the label and the cost are functions of the
pattern (`Pat.label`, `Pat.cost`); and the mass of a pattern is a product over lanes
(`historyProb`), so each factor is a one-lane probability that the release law bounds directly.
No hypothesis beyond the source: regions are summed away by `pattern_weight`.  Complete proof.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

namespace Alive

/-! ### The label is a function of the pattern -/

theorem win_congr {R : Finset (Fin n)} {r r' : Fin n → ℕ} (hr : ∀ i ∈ R, r i = r' i)
    (s t : ℕ) : win R r s t = win R r' s t :=
  filter_congr fun i hi => by rw [hr i hi]

theorem bit_congr {R : Finset (Fin n)} {r r' : Fin n → ℕ} {d d' : Fin n → ℤ}
    (hr : ∀ i ∈ R, r i = r' i) (hd : ∀ i ∈ R, d i = d' i) (s t : ℕ) :
    bit R r d s t = bit R r' d' s t := by
  have e : odd R r d s t = odd R r' d' s t := by
    unfold odd
    rw [win_congr hr]
    exact filter_congr fun i hi => by rw [hd i (win_subset R r' s t hi)]
  unfold bit
  rw [e]

theorem profileOf_congr {C R : Finset (Fin n)} {r r' : Fin n → ℕ} {d d' : Fin n → ℤ}
    (hr : ∀ i ∈ R, r i = r' i) (hd : ∀ i ∈ R, d i = d' i) (j : ℕ) :
    profileOf n C R r d j = profileOf n C R r' d' j := by
  unfold profileOf
  simp only [win_congr hr, bit_congr hr hd]

/-- The companions a pattern carries. -/
def Pat.C (D : Pat n) : Finset (Fin n) := univ.filter fun i => D i = .follow

/-- The census label of a pattern. -/
def Pat.label (D : Pat n) (j : ℕ) : Profile := profileOf n D.C D.R D.r D.d j

theorem patOf_C_eq (v : Population k n j x) : (patOf v).C = v.C := by
  ext i
  simp only [Pat.C, mem_filter, mem_univ, true_and]
  constructor
  · intro e
    rcases lane_cases v i with hi | hi | hi
    · rw [patOf_R v hi] at e; cases e
    · exact hi
    · rw [patOf_U v hi] at e; cases e
  · exact fun hi => patOf_C v hi

theorem patOf_label (v : Population k n j x) :
    (patOf v).label j = (exactSnapshot v).profile := by
  rw [profile_eq]
  unfold Pat.label
  rw [patOf_C_eq, patOf_R_eq]
  apply profileOf_congr
  · intro i hi
    unfold Pat.r
    rw [patOf_R v hi]
  · intro i hi
    unfold Pat.d
    rw [patOf_R v hi]

/-! ### The explicit family of patterns -/

/-- The entries a lane may carry at date `j`. -/
def lanes (j : ℕ) : Finset Lane :=
  insert .unused (insert .follow
    (((Icc 1 (j + 1)) ×ˢ (Icc (-4 : ℤ) 4)).image fun q => Lane.gone q.1 q.2))

/-- All patterns at date `j`. -/
def validPats (n j : ℕ) : Finset (Pat n) := Fintype.piFinset fun _ => lanes j

theorem patOf_valid (v : Population k n j x) : patOf v ∈ validPats n j := by
  refine Fintype.mem_piFinset.mpr fun i => ?_
  rcases lane_cases v i with hi | hi | hi
  · rw [patOf_R v hi]
    obtain ⟨a, b, c, e⟩ := v.valid i hi
    exact mem_insert_of_mem (mem_insert_of_mem (mem_image.mpr
      ⟨(v.r i, v.d i), mem_product.mpr ⟨mem_Icc.mpr ⟨a, b⟩, mem_Icc.mpr ⟨c, e⟩⟩, rfl⟩))
  · rw [patOf_C v hi]
    exact mem_insert_of_mem (mem_insert_self _ _)
  · rw [patOf_U v hi]
    exact mem_insert_self _ _

/-! ### The census in pattern form -/

variable (k : Fin 3) (hn : 0 < n) (hj : j < 44)

theorem regionLabel_pat (x : Ticket) (H : Region n) :
    regionLabel k hn hj x H = (regionPat k hn hj x H).label j :=
  (patOf_label _).symm

/-- **The census is bounded by a product-form sum over patterns.** -/
theorem censusPattern (p : Profile) :
    census k hn hj p ≤ Load.unitCap k * avg (fun x : Ticket =>
      ∑ D ∈ (validPats n j).filter (fun D => D.label j = p),
        (∏ i, probability (laneEv k x j (D i))) * D.cost) := by
  unfold census
  apply mul_le_mul_of_nonneg_left _ (Load.capPos _)
  apply avgMono
  intro x
  set F := (regions k hn hj x).filter (fun H => regionLabel k hn hj x H = p) with hF
  set T := ((regions k hn hj x).image (regionPat k hn hj x)).filter
    (fun D => D.label j = p) with hT
  have maps : ∀ H ∈ F, regionPat k hn hj x H ∈ T := by
    intro H mH
    obtain ⟨m, e⟩ := mem_filter.mp mH
    exact mem_filter.mpr ⟨mem_image_of_mem _ m, by rw [←regionLabel_pat]; exact e⟩
  rw [←sum_fiberwise_of_maps_to maps]
  have step : ∑ D ∈ T, ∑ H ∈ F.filter (fun H => regionPat k hn hj x H = D),
      regionWeight k hn hj x H ≤ ∑ D ∈ T, probability (patEv k x j D) * D.cost := by
    apply sum_le_sum
    intro D hD
    have lab := (mem_filter.mp hD).2
    have same : F.filter (fun H => regionPat k hn hj x H = D) =
        (regions k hn hj x).filter (fun H => regionPat k hn hj x H = D) := by
      ext H
      simp only [hF, mem_filter]
      constructor
      · rintro ⟨⟨m, _⟩, e⟩
        exact ⟨m, e⟩
      · rintro ⟨m, e⟩
        exact ⟨⟨m, by rw [regionLabel_pat, e]; exact lab⟩, e⟩
    rw [same]
    exact pattern_weight k hn hj x D
  refine step.trans ?_
  have sub : T ⊆ (validPats n j).filter (fun D => D.label j = p) := by
    intro D hD
    obtain ⟨m, lab⟩ := mem_filter.mp hD
    obtain ⟨H, _, e⟩ := mem_image.mp m
    refine mem_filter.mpr ⟨?_, lab⟩
    rw [←e]
    exact patOf_valid _
  have eq : ∀ D ∈ (validPats n j).filter (fun D : Pat n => D.label j = p),
      (∏ i, probability (laneEv k x j (D i))) * D.cost =
        probability (patEv k x j D) * D.cost := by
    intro D _
    unfold patEv
    rw [historyProb]
  rw [sum_congr rfl eq]
  exact sum_le_sum_of_subset_of_nonneg sub fun D _ _ =>
    mul_nonneg (probNN _) (costOf_nonneg _ _ _)

#print axioms censusPattern

end Alive
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
