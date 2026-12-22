import Uniform2754IncompleteSideFlagIndex
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.Layout.Backward
namespace FlagWeights
open _root_.Uniform2754.SideEval (decode decodeBack endpoint)
open _root_.Uniform2754.SideEval.Wide
open _root_.Uniform2754.SideEval.Wide.Four.Spec

def orient (flip : Bool) (z : Spot) := if flip then reflectSpot z else z

def address (flip : Bool) (z : Spot) := endId (orient flip z)

def sideRate (s : Four.Spec) (y : ℕ) (flip : Bool) (z : Spot) :=
  envelope s.L s.h s.cap y (orient flip z)

def mainPrice (s : Four.Spec) (y : ℕ) (flip : Bool) :=
  atLevel s.age (fun z => s.price + sideRate s y flip z)

def aliasPrice (s : Four.Spec) (y : ℕ) (flip : Bool) :=
  atLevel s.age (fun z => if z.1 = 10 then
    GapEdges.aliasFee z * (1 + sideRate s y flip z / s.price) else 0)

theorem orientMem (flip : Bool) {z : Spot} (hz : z ∈ slotsHere 1 11) :
    orient flip z ∈ slotsHere 1 11 := by
  cases flip
  · exact hz
  exact reflectedMem hz

theorem orientAge (flip : Bool) (z : Spot) : (orient flip z).1 = z.1 := by cases flip <;> rfl

theorem orientedDist (flip : Bool) {z : Spot} (age : z.1 = 10) :
    GapEdges.dist (orient flip z).2 = GapEdges.dist z.2 := by
  cases flip
  · rfl
  change GapEdges.dist (size z.1-z.2) = _
  rw [age,show size 10 = 1024 by rfl]
  unfold GapEdges.dist
  omega

private theorem clip (n : ℕ) :
    min ((1/2:ℚ)^n) (1/24) = 1/((max 24 (2^n:ℕ) : ℕ) : ℚ) := by
  rw [div_pow,one_pow]
  push_cast
  rcases le_total (24:ℚ) (2^n) with h|h
  · rw [max_eq_right h,min_eq_left (one_div_le_one_div_of_le (by norm_num) h)]
  rw [max_eq_left h,min_eq_right (one_div_le_one_div_of_le (by positivity) h)]

variable {z : Spot} {flip : Bool}

theorem endpointTen (hz : z ∈ slotsHere 1 11) (age : z.1 = 10)
    (small : intervals.right (orient flip z) < 2048) :
    ((address flip z / 2 : ℕ) : ℤ) = (orient flip z).2 := by
  have mem := orientMem flip hz
  have r := (indexTile _ mem small).2.2
  have x := ((slotsMem _).mp mem).2.1
  simp only [intervals,Cover.R,orientAge,age,show size 11 = 2048 by rfl,
    show size (11-10-1) = 1 by rfl,mul_one] at small r
  unfold address
  omega

theorem orientedPrior (hz : z ∈ slotsHere 1 11) (age : z.1 = 10)
    (small : intervals.right (orient flip z) < 2048) :
    Four.Spec.priorFee (address flip z) = GapEdges.aliasFee z := by
  have mem := orientMem flip hz
  have d := (indexTile _ mem small).1
  rw [orientAge,age] at d
  have e := endpointTen hz age small
  have l := orientedDist flip age
  have pos := ((slotsMem _).mp mem).2.1
  have top := ((slotsMem _).mp mem).2.2
  rw [one_mul,orientAge,age,show size 10 = 1024 by rfl] at top
  have dist : min (address flip z/2) (1024-address flip z/2) = (GapEdges.dist z.2).toNat := by
    rw [←l]
    unfold GapEdges.dist
    omega
  unfold Four.Spec.priorFee
  dsimp only
  rw [show (decode (address flip z)).1 = 10 from congrArg Prod.fst d,dist]
  simp only [GapEdges.aliasFee,GapEdges.raw,age,true_and]
  by_cases low : GapEdges.dist z.2 < 512
  · rw [if_pos (by omega),if_pos low,clip]
  rw [if_neg (by omega),if_neg low,min_eq_left (by norm_num : (0:ℚ) ≤ 1/24)]

theorem gridOfPass {s : Four.Spec} {gap y : ℕ} {D : Cover.Band Spot}
    (g : s.Valid) (hy : y ≤ s.last) (pass : ((s.lane gap y 0).row 0).2.2 = true)
    (ends : Endpoints D y (address flip))
    (right : ∀ z ∈ slotsHere 1 11, intervals.right (orient flip z) = D.right z) :
    Grid s D (address flip) gap y flip (mainPrice s y flip) (aliasPrice s y flip) := by
  refine ⟨g,hy,pass,ends,?_,?_⟩
  · intro u _ _ live
    by_contra ne
    simp [aliasPrice,atLevel,ne] at live
  intro u hu cap
  have mem := orientMem flip hu
  have small : intervals.right (orient flip u) < 2048 := by
    have last : s.last < 2048 := g.grid.last
    rw [right u hu]
    omega
  have d : decode (address flip u) = (u.1,(orient flip u).2.toNat) := by
    unfold address
    rw [(indexTile _ mem small).1,orientAge]
  by_cases a : s.age ≤ u.1
  · have fee : sideRate s y flip u = (s.unitsAt (address flip u) y:ℚ)/2048 := by
      unfold sideRate unitsAt envelope
      rw [d,orientAge]
    refine Or.inr ⟨by rw [d]; exact a,?_,?_,?_⟩
    · simp only [mainPrice,atLevel,if_pos a,fee,Four.Spec.plain]
    · simp only [aliasPrice,atLevel,if_pos a,fee,Four.Spec.extra]
      by_cases h : u.1 = 10
      · rw [if_pos h,orientedPrior hu h small]
      simp [Four.Spec.priorFee,d,h]
    intro live
    have age : u.1 = 10 := by
      by_contra ne
      simp [Four.Spec.extra,Four.Spec.priorFee,d,ne] at live
    have e := endpointTen hu age small
    have outside : min (address flip u/2) (1024-address flip u/2) < 512 := by
      by_contra no
      simp [Four.Spec.extra,Four.Spec.priorFee,no] at live
    rw [show edgeFlag u = (true,decide (u.2 < 512)) by simp [edgeFlag,age]]
    cases flip <;> simp only [orient,Bool.false_eq_true,if_false,if_true,
      reflectSpot,age,show size 10 = 1024 by rfl] at e <;>
      split <;> simp <;> omega
  exact Or.inl (by simp [mainPrice,aliasPrice,atLevel,a])

#print axioms gridOfPass
end FlagWeights
end Stem.Layout.Backward
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
