import Uniform2754ChainRadiusProofJointShiftLightHotCap
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 32000
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint
set_option exponentiation.threshold 1500000
open PhysicalSum.ChainRim
namespace WideFinal
set_option maxHeartbeats 4500000
open Bands.Cohorts.ChainRim.Narrow.Carry (finalCeiling lastLayer)
open Bands.Cohorts.ChainRim.Adjusted.Tight
open PhysicalSum.ChainRim.PackedRow.MenuDP
set_option maxHeartbeats 7500000
set_option maxRecDepth 44000
open PhysicalSum.ChainRim.PackedRow.MenuDP.Shift
open Wide.History2754.Draws
open Wide.History2754.Draws
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk


open Polynomial _root_.Uniform2754.Small.Packed

def extraPoly (x y : ℕ[X]) : Prop := ∃ z, y=x+z

theorem extraPolyMul {a b c d : ℕ[X]} (u : extraPoly a b) (v : extraPoly c d) :
    extraPoly (a*c) (b*d) := by
  obtain ⟨x,rfl⟩ := u
  obtain ⟨y,rfl⟩ := v
  refine ⟨a*y+x*(c+y),?_⟩
  rw [add_mul,mul_add,add_assoc]

theorem extraPolyPow {a b : ℕ[X]} (u : extraPoly a b) (n : ℕ) :
    extraPoly (a^n) (b^n) := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih => rw [pow_succ,pow_succ]; exact extraPolyMul ih u

def highLane (n m D : ℕ) := laneWord [⟨n,8,8,0,1⟩] 0 m D

theorem lanePoly (L : List LatePair.Joint.Group) (age : ℕ) (ha : age ≤ 1)
    (ok : ∀ c ∈ L,c.enter ≤ 8 ∧ c.unit ≤ 8 ∧ c.age=age) :
    extraPoly (jointSeries (29-age) (L.map (setLane 1)))
      ((Polynomial.C 8 * Polynomial.X^1 + (Polynomial.C 8 * Polynomial.X^29 + 1)) ^ span L) := by
  induction L with
  | nil => exact ⟨0, by simp [jointSeries,span]⟩
  | cons c L ih =>
    have hc := ok c (List.mem_cons_self)
    rw [List.map_cons,jointSeries,show span (c::L)=c.n+span L by simp [span],pow_add _ c.n (span L)]
    refine extraPolyMul (extraPolyPow ?_ _) (ih (fun x hx => ok x (List.mem_cons_of_mem c hx)))
    simp only [setLane,show 29-age+c.age=29 by omega]
    refine ⟨Polynomial.C (8-c.enter) * Polynomial.X^1 + Polynomial.C (8-c.unit)*Polynomial.X^29, ?_⟩
    have e : Polynomial.C 8 = Polynomial.C c.enter + (Polynomial.C (8-c.enter) : ℕ[X]) := by
      rw [← map_add,Nat.add_sub_of_le hc.1]
    have u : Polynomial.C 8 = Polynomial.C c.unit + (Polynomial.C (8-c.unit) : ℕ[X]) := by
      rw [← map_add,Nat.add_sub_of_le hc.2.1]
    conv_lhs => lhs; lhs; rw [e]
    conv_lhs => rhs; lhs; lhs; rw [u]
    rw [add_mul,add_mul]
    ac_rfl

theorem laneHigh (L : List LatePair.Joint.Group) (age m D : ℕ) (ha : age ≤ 1)
    (sz : span L ≤ 28) (ok : ∀ c ∈ L,c.enter ≤ 8 ∧ c.unit ≤ 8 ∧ c.age=age) :
    laneWord L age m D ≤ highLane (span L) m D := by
  let M : List LatePair.Joint.Group := [⟨span L,8,8,0,1⟩]
  have fit : (jointSeries (29-age) (L.map (setLane 1))).eval 1 < 2^128 := by
    rw [jointEval]
    exact safeLane _ L sz (by intro c hc; have h := ok c hc;omega)
  have fit' : (jointSeries (29-0) (M.map (setLane 1))).eval 1 < 2^128 := by
    rw [jointEval]
    exact safeLane _ M (by simpa [M,span] using sz) (by simp [M])
  change _ ≤ laneWord M 0 m D
  unfold laneWord
  rw [← jointEval,← jointEval,polynomial_limb _ _ fit,polynomial_limb _ _ fit']
  obtain ⟨z,h⟩ := lanePoly L age ha ok
  simp only [M,List.map_cons,List.map_nil,jointSeries,setLane,Nat.sub_zero,add_zero,mul_one]
  rw [h,coeff_add]
  exact Nat.le_add_right _ _

#print axioms laneHigh

theorem coldLaneStrong (q : ℕ) (hq : q ≤ 28) (d : Fin 4) (w : Window) (x y : ℕ) :
    coldLane q d w x y ≤ highLane (q-w.k-w.x) x y := by
  unfold coldLane chooseMax
  apply boolMax_le.mpr
  intro a
  split
  · next h =>
    let f := away a
    have hb := (flagYes ..).mp h
    have b := hb.1.2.2.2.1
    have s := hb.2
    have spanEq : span (coldGroups (upperProfile q d w 0 0 f)) = q-w.k-w.x := by
      unfold upperProfile
      refine fixedSpan _ _ _ _ ((f 2).toNat+(f 3).toNat) ((f 4).toNat+(f 5).toNat) _
        ?_ ?_ ?_ le_rfl le_rfl
      · unfold f; omega
      · exact ((flagYes ..).mp h).1.2.1
      · exact s
    refine (laneHigh _ 0 _ _ (by decide) ?_ ?_).trans (by rw [spanEq])
    · rw [spanEq];omega
    intro c hc
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hc
    exact (show ∀ z ∈ coldCodes,z.1≤8 ∧ z.2.2.1≤8 ∧ z.2.2.2=0 by decide) z hz
  exact Nat.zero_le _

theorem hotLaneStrong (q : ℕ) (hq : q ≤ 28) (d : Fin 4) (w : Window) (x y : ℕ) (a : Bool) :
    hotLane q d w x y a ≤ highLane w.x x y := by
  unfold hotLane chooseMax
  apply boolMax_le.mpr
  intro t
  split
  · next h =>
    let f := near t
    let g := upperProfile q d w 0 0 f
    have hb := (flagYes ..).mp h
    have c : (f 0).toNat+(f 1).toNat ≤ w.x := hb.1.1
    have b := hb.1.2.2.2.1
    have hw : w.x ≤ 28 := by omega
    have eq : span (hotGroups g) = w.x := by
      simp only [g,upperProfile,upperCold,span,hotGroups,hotCodes,List.map_cons,
        List.map_nil,List.sum_cons,List.sum_nil,groupOf,LatePair.decode]
      omega
    have eq' : span (quietGroups g) = w.x := by
      simp only [g,upperProfile,upperCold,span,quietGroups,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,LatePair.decode]
      omega
    change (if a then laneWord (quietGroups g) 1 x y else
      laneWord (hotGroups g) 1 x y - laneWord (quietGroups g) 1 x y) ≤ _
    split
    · refine (laneHigh _ 1 _ _ (by decide) (eq'.le.trans hw) ?_).trans (by rw [eq'])
      intro v hv
      simp only [quietGroups,List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl|rfl|rfl <;> norm_num
    · refine (Nat.sub_le _ _).trans ((laneHigh _ 1 _ _ (by decide) (eq.le.trans hw) ?_).trans (by rw [eq]))
      intro v hv
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hv
      exact (show ∀ z ∈ hotCodes,z.1≤8 ∧ z.2.2.1≤8 ∧ z.2.2.2=1 by decide) z hz
  exact Nat.zero_le _

#print axioms hotLaneStrong
end WideFinal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
