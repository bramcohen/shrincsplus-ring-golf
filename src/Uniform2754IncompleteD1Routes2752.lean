import Uniform2754IncompleteD1AreaSchedule2752

/-! One deterministic D1 schedule per load, date and area cap function.
See docs/reduction/D1Routes2752.md. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open scoped Classical
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.D1.At2752.RouteChoice

abbrev Decoded (t : ℕ) := {r : _root_.Uniform2754.IncompleteRows.Route //
  _root_.Uniform2754.IncompleteRows.Route.allowed t r}

abbrev CutOK (t b : ℕ) := _root_.Uniform2754.IncompleteRows.Route.allowed t (.cut b)

theorem fallback (t b : ℕ) (h : ¬CutOK t b) : routeOf t b = routeOf t 0 := by
  have zero : ¬CutOK t 0 := by simp [CutOK, _root_.Uniform2754.IncompleteRows.Route.allowed]
  rw [routeOf_eq, routeOf_eq]
  unfold routeAt
  rw [dif_neg h, dif_neg zero]

section
variable {t : ℕ}

theorem hasBest (f : Decoded t → ℚ≥0) :
    ∃ a : ℕ, ∀ b : ℕ, f (routeOf t a) ≤ f (routeOf t b) := by
  let s : Finset ℕ := insert 0 [28,32,36,40,44].toFinset
  have hz : 0 ∈ s := mem_insert_self _ _
  obtain ⟨a,_,least⟩ := exists_min_image s (fun b => f (routeOf t b)) ⟨0,hz⟩
  refine ⟨a, fun b => ?_⟩
  by_cases h : CutOK t b
  · exact least b (mem_insert_of_mem (List.mem_toFinset.mpr h.1))
  · rw [fallback t b h]
    exact least 0 hz

/-- Least code among all minimizers, so path wins ties, followed by ascending cuts. -/
def best (f : Decoded t → ℚ≥0) := Nat.find (hasBest f)

theorem best_le (f : Decoded t → ℚ≥0) (b : ℕ) :
    f (routeOf t (best f)) ≤ f (routeOf t b) :=
  Nat.find_spec (hasBest f) b

theorem best_code (f : Decoded t → ℚ≥0) :
    best f = 0 ∨ CutOK t (best f) := by
  by_cases h : CutOK t (best f)
  · exact .inr h
  · left
    have h0 : ∀ b, f (routeOf t 0) ≤ f (routeOf t b) := by
      rw [← fallback t (best f) h]
      exact best_le f
    exact Nat.eq_zero_of_le_zero (Nat.find_min' (hasBest f) h0)

theorem decoded (f : Decoded t → ℚ≥0) :
    routeOf t (best f) = routeAt t (best f) ∧
      ((best f = 0 ∧ (routeOf t (best f)).val = .path) ∨
        (CutOK t (best f) ∧ (routeOf t (best f)).val = .cut (best f))) := by
  refine ⟨routeOf_eq _ _, ?_⟩
  rcases best_code f with h|h
  · left
    exact ⟨h, by rw [h]; rfl⟩
  · right
    refine ⟨h, ?_⟩
    rw [routeOf_eq]
    unfold routeAt
    rw [dif_pos h]

end

variable (cost : ℕ → Bool → ℚ) (q t : ℕ)

def levelScore (L c h : ℕ) (v : Decoded t) :=
  dotOf q t (exactLevel q L c h v)

def zeroRoutes : Routes := ⟨fun _ _ _ => 0, fun _ => 0⟩

def areaScore (L : ℕ) (v : Decoded t) : ℚ≥0 :=
  let a := schedule zeroRoutes
  ∑ r ∈ range (q+1), rate firstWindows Terminal.grid Terminal.repairPrice q t r v.val *
    nonnegPart (Layout.areaScale (L:=L) (tiltOf a q t L) Terminal.grid r (priceOf a L) (xOf a L r) *
      caps cost L r / xOf a L r ^ r)

def optimal : Routes where
  forest L c h := best (levelScore q t L c h)
  area L := best (areaScore cost q t L)

theorem marker_le (b : Routes) (L c : ℕ) :
    markerOf (schedule (optimal cost q t)) q t L c ≤ markerOf (schedule b) q t L c := by
  simp only [markerOf, List.map_ofFn, List.sum_ofFn]
  exact sum_le_sum fun i _ => best_le (levelScore q t L c (i.val+1)) (b.forest L c (i.val+1))

theorem area_le (b : Routes) (L : ℕ) :
    capDot (schedule (optimal cost q t)) (caps cost) q t L ≤
      capDot (schedule b) (caps cost) q t L :=
  best_le (areaScore cost q t L) (b.area L)

/-- Marker and area comparison schedules may be supplied separately. The resulting
bounds both hold at the same chosen schedule. -/
theorem joint (m : ℕ) (mk : ℕ → ℕ → ℚ≥0) (ad : ℕ → ℚ≥0)
    (b d : Routes) (hm : MarkerWords (schedule b) mk q t m)
    (ha : ∀ s < gapLimit q (t+11), (schedule d).explicit q m (s+1) = false →
      capDot (schedule d) (caps cost) q t (s+1) ≤ ad (s+1)) :
    MarkerWords (schedule (optimal cost q t)) mk q t m ∧
    ∀ s < gapLimit q (t+11), (schedule (optimal cost q t)).explicit q m (s+1) = false →
      capDot (schedule (optimal cost q t)) (caps cost) q t (s+1) ≤ ad (s+1) :=
  ⟨fun L c h => (marker_le cost q t b L c).trans (hm L c h),
    fun s hs h => (area_le cost q t d (s+1)).trans (ha s hs h)⟩

/-- The exact words show simultaneous realizability before any numerical rounding. -/
theorem witness (m : ℕ) :
    ∃ (b : Routes) (mk : ℕ → ℕ → ℚ≥0) (ad : ℕ → ℚ≥0),
      b = optimal cost q t ∧ MarkerWords (schedule b) mk q t m ∧
      ∀ L, capDot (schedule b) (caps cost) q t L ≤ ad L :=
  ⟨optimal cost q t, markerOf (schedule (optimal cost q t)) q t,
    capDot (schedule (optimal cost q t)) (caps cost) q t, rfl,
    fun _ _ _ => le_rfl, fun _ => le_rfl⟩

variable {M : Fin 44 → Fin 3 → Fin 28 → ℕ → ℚ≥0} {targets : Targets}
  {i : Fin 28} {j : Fin 44} {k : Fin 3}

/-- Changing routes preserves every packed field. The two separate numerical
inequalities for the replacement schedule follow from joint. -/
def reroute (x : CellCheckHatAt M targets i j k) {b : Routes} (eq : x.schedule = schedule b) :
    CellCheckHatAt M targets i j k where
  schedule := schedule (optimal cost (i.val+1) (j.val+1))
  pick := x.pick
  marker := x.marker
  areaDot := x.areaDot
  momentsWord := x.momentsWord
  termsWord := x.termsWord
  areaWord := x.areaWord
  fit := by
    have h := x.fit
    rw [eq] at h
    exact h
  forest := by
    have h := x.forest
    rw [eq] at h
    exact h
  area := by
    have h := x.area
    rw [eq] at h
    exact h
  fits := x.fits

theorem fixed (x : CellCheckHatAt M targets i j k) {b : Routes} (eq : x.schedule = schedule b) :
    (reroute cost x eq).schedule = schedule (optimal cost (i.val+1) (j.val+1)) := rfl

/-- A whole cell transported to the fixed choice, including both numerical obligations. -/
theorem fixedSound (x : CellCheckHatAt M targets i j k) {b : Routes}
    (eq : x.schedule = schedule b) (m : ℕ)
    (hm : MarkerWords x.schedule x.marker (i.val+1) (j.val+1) m)
    (ha : ∀ s < gapLimit (i.val+1) (j.val+1+11),
      x.schedule.explicit (i.val+1) m (s+1) = false →
      capDot x.schedule (caps cost) (i.val+1) (j.val+1) (s+1) ≤ x.areaDot (s+1)) :
    let y := reroute cost x eq
    MarkerWords y.schedule y.marker (i.val+1) (j.val+1) m ∧
      ∀ s < gapLimit (i.val+1) (j.val+1+11),
        y.schedule.explicit (i.val+1) m (s+1) = false →
        capDot y.schedule (caps cost) (i.val+1) (j.val+1) (s+1) ≤ y.areaDot (s+1) := by
  rw [eq] at hm ha
  exact joint cost (i.val+1) (j.val+1) m x.marker x.areaDot b b hm ha

#print axioms fixedSound
#print axioms decoded
#print axioms marker_le
#print axioms area_le
#print axioms joint
#print axioms witness
#print axioms reroute
#print axioms fixed

end Stem.D1.At2752.RouteChoice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
