import Uniform2754ChainOrderedProofOwner
import Uniform2754ChainLateProofRegions
import Uniform2754ChainRepairPhysicalReduction
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial Reentry.Paired Reentry.Uniform2754.HighSource.Return.OrbitBill

/-- The ordered route assigns one distinct real label to each marker. -/
def fixedMarks (g : List Tile) (h : g.length ≤ n) : List (Cover.Mark (Fin n)) :=
  List.ofFn fun i : Fin g.length => ⟨(g.get i).1, (g.get i).2, Fin.castLEEmb h i⟩

variable {g : List Tile}

theorem fixedDraw (h : g.length ≤ n) (legal : Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical.fits g) :
    drawPrice k n j g x = (n.descFactorial g.length : ℚ) *
      probability (fixedRole k x j g (Fin.castLEEmb h)) := by
  rw [drawPrice,dif_pos h,double h]
  apply congrArg ((n.descFactorial g.length : ℚ) * ·)
  apply congrArg avg
  funext X
  apply congrArg probability
  funext Y
  symm
  exact propext (spliceDecomp h legal)

theorem fixedBatch (h : g.length ≤ n)
    (old : Reentry.Uniform2754.HighSource.history v.H b) (e : fixedRole k x j g (Fin.castLEEmb h) b) :
    b ∈ Fintype.piFinset (populationBatch v (fixedMarks g h)) := by
  refine Fintype.mem_piFinset.mpr fun i => (takeTicket _ _).mpr ⟨old i,?_⟩
  intro z hz eq
  obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hz
  rw [←eq]
  exact e.2 a

/-- In a fixed injection a label has exactly one marker. The only
extra information needed beyond its prefix is its site at release. -/
theorem fixedExposed (h : g.length ≤ n) (i : Fin g.length)
    (last : j+1+(g.get i).1 ≤ 46) :
    Exposed k (j+1+(g.get i).1) (marked v (fixedMarks g h) (Fin.castLEEmb h i)) := by
  intro c hc l y z t
  refine ⟨stablePrefix v _ c (by omega) l y z t.1,?_⟩
  intro p hp eq
  obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hp
  have same : a = i := (Fin.castLEEmb h).injective eq
  subst a
  unfold matchesAt
  dsimp only
  rw [Wide.start _ _ _ _ hc last]
  exact t.2 _ (List.mem_ofFn.mpr ⟨i,rfl⟩) eq

/-- Cover by positive prefix regions before altering any marker. A region
retains the original suffix on the same bucket. Regions may overlap. -/
def routeRegions (h : g.length ≤ n) (hn : 0 < n) (hj : j < 44) (k : Fin 3) (x : Ticket) :=
  (n.descFactorial g.length : ℚ) * ∑ H ∈ regions k hn hj x,
    probability (fun b => b ∈ Fintype.piFinset
      (populationBatch (representative k hn hj x H) (fixedMarks g h)) ∧
        Reentry.Uniform2754.HighSource.suffix k n x j b)

private theorem coverSum {I A : Type} [Fintype A] (s : Finset I)
    (P : A → Prop) (Q : I → A → Prop)
    (cover : ∀ a, P a → ∃ i ∈ s, Q i a) :
    probability P ≤ ∑ i ∈ s, probability (Q i) := by
  unfold probability avg
  rw [←sum_div,sum_comm (s:=s)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro a _
  have nn (i : I) (_ : i ∈ s) : 0 ≤ Masks.ind (Q i a) := by
    unfold Masks.ind
    split <;> norm_num
  by_cases h : P a
  · obtain ⟨i,hi,q⟩ := cover a h
    exact le_trans (by simp only [Masks.ind, if_pos h, if_pos q, le_refl])
      (single_le_sum (f:=fun i => Masks.ind (Q i a)) nn hi)
  simpa only [Masks.ind, if_neg h] using sum_nonneg (f:=fun i => Masks.ind (Q i a)) nn

theorem drawRegions (h : g.length ≤ n) (hn : 0 < n) (hj : j < 44) (legal : Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical.fits g) :
    drawPrice k n j g x ≤ routeRegions h hn hj k x := by
  rw [fixedDraw h legal,routeRegions]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply coverSum
  intro B e
  obtain ⟨H,hH,hb⟩ := regionCover k hn hj x B e.1.1
  exact ⟨H,hH,fixedBatch _ h hb e,e.1.2⟩

#print axioms drawRegions
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
