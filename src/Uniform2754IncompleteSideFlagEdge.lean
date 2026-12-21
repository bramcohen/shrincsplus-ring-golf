import Uniform2754IncompleteSideFlagGeometry
import Uniform2754IncompleteSideFlagSource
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
open _root_.Uniform2754.SideEval.Wide

def firstMark (s : Four.Spec) (z : Spot) :=
  atLevel s.age (fun u => if u.1 < 10 ∧ (u.2 = 0 ∨ u.2 = size u.1)
    then s.price * GapEdges.sourcePrice u else 0) z

theorem firstNN {s : Four.Spec} (g : s.Valid) (z : Spot) : 0 ≤ firstMark s z := by
  unfold firstMark
  apply atLevelNN
  intro u
  split
  · exact mul_nonneg (Four.Spec.positive g).le (zero_le_one.trans (GapEdges.sourceOne _))
  exact le_rfl

theorem markSplit (s : Four.Spec) (y : ℕ) (flip : Bool) (z : Spot) :
    atLevel s.age (markedFee s.price (sideRate s y flip)) z =
      aliasPrice s y flip z + firstMark s z := by
  unfold aliasPrice firstMark atLevel markedFee
  dsimp only
  split_ifs <;> first | omega | ring

private theorem rightEdge {z : Spot} (hz : z ∈ slotsHere 1 11)
    (small : intervals.right z < 2048) : z.2 ≠ size z.1 := by
  intro e
  have age := ((slotsMem _).mp hz).1
  have h : size z.1 * size (11-z.1-1) = 1024 := by
    rw [size,size,←pow_add,show z.1+(11-z.1-1) = 10 by omega]
    norm_num
  have pos := size_pos (11-z.1-1)
  simp only [intervals,Cover.R,show size 11 = 2048 by rfl,e,add_mul,
    one_mul,mul_assoc,h] at small
  omega

variable {s : Four.Spec} {z : Spot} {flip : Bool}

theorem firstShape (hz : z ∈ slotsHere 1 11)
    (small : intervals.right (orient flip z) < 2048) (live : firstMark s z ≠ 0) :
    s.age ≤ z.1 ∧ z.1 < 10 ∧ (orient flip z).2 = 0 ∧ edgeFlag z = (false,flip) := by
  unfold firstMark atLevel at live
  dsimp only at live
  split_ifs at live with age site
  · obtain ⟨low,side⟩ := site
    have ne := rightEdge (orientMem flip hz) small
    have pos := size_pos z.1
    refine ⟨age,low,?_⟩
    cases flip
    · change z.2 ≠ size z.1 at ne
      have e := side.resolve_right ne
      exact ⟨e,by simp [edgeFlag,low.ne,e]⟩
    change size z.1-z.2 ≠ size z.1 at ne
    have e : z.2 = size z.1 := by omega
    exact ⟨show size z.1-z.2 = 0 by omega,by simp [edgeFlag,low.ne,show z.2 ≠ 0 by omega]⟩
  all_goals exact (live rfl).elim

theorem sourceShape (hz : z ∈ slotsHere 1 11)
    (small : intervals.right (orient flip z) < 2048) (live : firstMark s z ≠ 0) :
    intervals.left (orient flip z) = 0 ∧ address flip z = 2^(10-z.1) ∧
      firstMark s z = s.sourcePrice (address flip z) := by
  obtain ⟨age,low,zero,_⟩ := firstShape hz small live
  have sub : 11-z.1-1 = 10-z.1 := by omega
  have pos := size_pos (10-z.1)
  have addr : address flip z = 2^(10-z.1) := by
    have r := (indexTile _ (orientMem flip hz) small).2.2
    simp only [intervals,Cover.R,zero,orientAge,sub,mul_zero,zero_add,one_mul,
      show size 11 = 2048 by rfl] at r small
    unfold address
    have caster : ((2^(10-z.1):ℕ):ℤ) = size (10-z.1) := by simp [size]
    omega
  refine ⟨?_,addr,?_⟩
  · simp only [intervals,Cover.L,zero,orientAge,sub,mul_zero,zero_sub,neg_mul,one_mul]
    omega
  have edge : z.1 < 10 ∧ (z.2 = 0 ∨ z.2 = size z.1) := by
    by_contra ne
    simp [firstMark,atLevel,ne] at live
  simp only [firstMark,atLevel,if_pos age,if_pos edge,GapEdges.sourcePrice,
    GapEdges.charge,Four.Spec.sourcePrice,addr]
  rw [div_pow,one_pow,←mul_div_assoc,mul_one]
  push_cast
  rw [mul_div_assoc,←max_div_div_right (by positivity : (0:ℚ) ≤ 2^(10-z.1)),
    div_self (by positivity)]

#print axioms firstShape
#print axioms sourceShape
end FlagWeights
end Stem.Layout.Backward
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
