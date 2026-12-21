import Uniform2754IncompleteSideMarkBoundary
import Uniform2754IncompleteSideFlagPrice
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
open _root_.Uniform2754.SideEval.Wide.Four.Spec

def marks : Finset Flags := ({(true,false),(true,true)} : Flags).powerset

def idx (flip : Bool) (a : Flags) :=
  (if (true,!flip) ∈ a then 1 else 0) + (if (true,flip) ∈ a then 2 else 0)

theorem indexLt (flip : Bool) (a : Flags) : idx flip a < 4 := by
  unfold idx
  split_ifs <;> decide

theorem emptyIndex (flip : Bool) : idx flip ∅ = 0 := by simp [idx]

theorem selfClosed {z : Spot} (hz : z.1 = 10) (a : Flags) (ha : a ∈ marks) :
    insert (edgeFlag z) a ∈ marks ∧ a.erase (edgeFlag z) ∈ marks := by
  rw [marks,mem_powerset] at ha
  have mem : edgeFlag z ∈ ({(true,false),(true,true)} : Flags) := by
    simp only [edgeFlag,hz,decide_true]
    cases decide (z.2 < 512) <;> simp
  exact ⟨mem_powerset.mpr (insert_subset mem ha),
    mem_powerset.mpr ((erase_subset _ _).trans ha)⟩

def fraction (v y b : ℕ) (flip : Bool) (a : Flags) : ℚ :=
  (digit 128 ((y-b)*4+idx flip a) v : ℚ) / 2^76

theorem priorFirst (v y b : ℕ) (flip : Bool) (a : Flags) :
    carry (true,!flip) (fraction v y b flip) a =
      (previous v y b 1 (idx flip a) : ℚ) / 2^76 := by
  have ne : flip ≠ !flip := by cases flip <;> decide
  by_cases x : (true,!flip) ∈ a <;> by_cases z : (true,flip) ∈ a <;>
    simp [carry,fraction,previous,idx,Four.free,x,z,ne]

theorem priorSecond (v y b : ℕ) (flip : Bool) (a : Flags) :
    carry (true,flip) (fraction v y b flip) a =
      (previous v y b 2 (idx flip a) : ℚ) / 2^76 := by
  have ne : (!flip) ≠ flip := by cases flip <;> decide
  by_cases x : (true,!flip) ∈ a <;> by_cases z : (true,flip) ∈ a <;>
    simp [carry,fraction,previous,idx,Four.free,x,z,ne]

theorem stepPrice {s : Four.Spec} {b v y : ℕ}
    (g : s.Valid) (hb : 0 < b) (hi : b ≤ y) (hy : y ≤ s.last) (a : Flags)
    (ok : s.batch.fits b v = true) (age : s.age ≤ (_root_.Uniform2754.SideEval.decode b).1)
    (flip : Bool) (tag : EdgeFlag)
    (matchTag : s.extra b y ≠ 0 →
      tag = if b/2 < 512 then (true,!flip) else (true,flip)) :
    s.plain b y * fraction v y b flip a +
      s.extra b y * carry tag (fraction v y b flip) a ≤
      fraction (s.cost b v) y b flip a := by
  have h := rationalPrice g hb hi hy (indexLt flip a) ok age
  have step : s.extra b y * carry tag (fraction v y b flip) a =
      s.extra b y * ((previous v y b (direction b) (idx flip a) : ℚ) / 2^76) := by
    by_cases e : s.extra b y = 0
    · simp [e]
    rw [matchTag e,Four.Spec.direction]
    split
    · rw [priorFirst]
    rw [priorSecond]
  rw [step,fraction,fraction,←mul_div_assoc,←mul_div_assoc,←add_div]
  exact div_le_div_of_nonneg_right h (by positivity)

structure Grid (s : Four.Spec) (D : Cover.Band Spot) (addr : Spot → ℕ)
    (gap y : ℕ) (flip : Bool) (F G : Spot → ℚ) : Prop where
  valid : s.Valid
  small : y ≤ s.last
  success : ((s.lane gap y 0).row 0).2.2 = true
  ends : Endpoints D y addr
  mark : ∀ z ∈ slotsHere 1 11, D.right z ≤ y → G z ≠ 0 → z.1 = 10
  prices : ∀ z ∈ slotsHere 1 11, D.right z ≤ y →
    (F z = 0 ∧ G z = 0) ∨
    (s.age ≤ (_root_.Uniform2754.SideEval.decode (addr z)).1 ∧
      F z = s.plain (addr z) y ∧ G z = s.extra (addr z) y ∧
      (s.extra (addr z) y ≠ 0 →
        edgeFlag z = if addr z / 2 < 512 then (true,!flip) else (true,flip)))

variable {s : Four.Spec} {D : Cover.Band Spot} {addr : Spot → ℕ}
  {gap y : ℕ} {flip : Bool} {F G : Spot → ℚ}

def Grid.sweep (h : Grid s D addr gap y flip F G) : Sweep D addr gap y F G where
  keys := marks
  empty := mem_powerset.mpr (empty_subset _)
  lane a := s.lane gap y (idx flip a)
  factor _ := 1/2^76
  valid _ _ := laneValid h.valid h.small _ _
  checked _ _ := h.success
  gaps _ _ := rfl
  stops _ _ := rfl
  nn _ _ := by positivity
  seed := by
    simp only [lane,emptyIndex]
    norm_num
  closed := by
    intro r _ z hz hG a ha
    obtain ⟨mem,live⟩ := mem_filter.mp hz
    exact selfClosed (h.mark z mem live.1.2 hG) a ha
  price := by
    intro r _ z hz a _
    obtain ⟨mem,⟨⟨_,cap⟩,_,adv⟩⟩ := mem_filter.mp hz
    change D.right z ≤ (y:ℤ) at cap
    change (r:ℤ) < D.right z at adv
    rcases h.prices z mem cap with ⟨zero,no⟩|⟨age,plainEq,extraEq,tag⟩
    · rw [zero,no,zero_mul,zero_mul,zero_add]
      positivity
    have e := (h.ends.aligned z mem cap).2
    have hi : addr z ≤ y := by omega
    have small := hi.trans h.small
    have tab := Lane.rowReady (laneValid h.valid h.small gap 0) small
      (Lane.passAt h.success small)
    have price := stepPrice h.valid (show 0 < addr z by omega) hi h.small a
      (v := (s.lane gap y 0).vector (addr z) (r+gap+1))
      (tab.fits _) age flip (edgeFlag z) tag
    rw [plainEq,extraEq]
    simp only [fraction,div_eq_mul_inv] at price
    simp only [one_div]
    exact price

#print axioms Grid.sweep
#print axioms selfClosed
#print axioms stepPrice
end FlagWeights
end Stem.Layout.Backward
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
