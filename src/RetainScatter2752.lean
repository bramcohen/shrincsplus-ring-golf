import RetainForwardUnit2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint (gridUnit)
open Paired.Duty.Numeric Paired.RapidRank
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Forward RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 65536

namespace Scatter
abbrev Cont := Paired.Duty.Numeric.Kernel
abbrev Target := Bool × Window
abbrev Form := Cont → ℕ

def atTarget (z : Target) (F : Cont) := F z.1 true z.2
def ones : Cont := fun _ _ _ => 1
def point (z : Target) : Cont := fun i _ w => if (i,w) = z then 1 else 0
def outside (S : Finset Target) (F : Cont) : Cont :=
  fun i j w => if (i,w) ∈ S then 0 else F i j w

def dot (S : Finset Target) (M : Target → ℕ) : Form :=
  fun F => ∑ z ∈ S, M z * atTarget z F

structure Atomic (L : Form) : Prop where
  partition : ∀ S F, L F = dot S (fun z => L (point z)) F + L (outside S F)
  vanish : ∀ S, L (outside S ones) = 0 → ∀ F, L (outside S F) = 0

theorem single (z : Target) : Atomic (atTarget z) := by
  constructor
  · intro S F
    by_cases h : z ∈ S
    · unfold dot
      rw [sum_eq_single_of_mem z h]
      · simp [atTarget, point, outside, h]
      · intro y _ ne
        simp [atTarget, point, Ne.symm ne]
    · have zero : dot S (fun y => atTarget z (point y)) F = 0 := by
        refine sum_eq_zero fun y hy => ?_
        have ne : z ≠ y := by rintro rfl; contradiction
        simp [atTarget, point, ne]
      rw [zero, zero_add]
      simp [atTarget, outside, h]
  · intro S h F
    by_cases hz : z ∈ S
    · simp [atTarget, outside, hz]
    · simp [atTarget, outside, hz, ones] at h

theorem zero : Atomic (fun _ => 0) := by
  constructor
  · intros
    simp [dot]
  · intros
    rfl

theorem scaleForm {L : Form} (h : Atomic L) (a : ℕ) :
    Atomic (fun F => a * L F) := by
  constructor
  · intro S F
    rw [h.partition S F]
    simp only [dot, mul_add, Finset.mul_sum, mul_assoc]
  · intro S hz F
    rcases Nat.mul_eq_zero.mp hz with ha | hl
    · rw [ha, zero_mul]
    · rw [h.vanish S hl F, mul_zero]

theorem addForm {L P : Form} (h : Atomic L) (g : Atomic P) :
    Atomic (fun F => L F + P F) := by
  constructor
  · intro S F
    rw [h.partition S F, g.partition S F]
    simp only [dot, add_mul, sum_add_distrib]
    ac_rfl
  · intro S hz F
    rw [h.vanish S (by omega) F, g.vanish S (by omega) F, add_zero]

theorem sumForm {α : Type*} (S : Finset α) (f : α → Form)
    (h : ∀ x ∈ S, Atomic (f x)) : Atomic (fun F => ∑ x ∈ S, f x F) := by
  constructor
  · intro T F
    have eq := sum_congr (show S = S from rfl) (fun x hx => (h x hx).partition T F)
    rw [eq, sum_add_distrib]
    simp only [dot, Finset.sum_mul]
    rw [sum_comm (s := S) (t := T)]
  · intro T hz F
    refine sum_eq_zero fun x hx => (h x hx).vanish T ?_ F
    have le := single_le_sum (f := fun y => f y (outside T ones)) (fun _ _ => Nat.zero_le _) hx
    exact Nat.eq_zero_of_le_zero (le.trans hz.le)

theorem transfer {L : Form} (h : Atomic L) (S : Finset Target)
    (M : Target → ℕ) (U : ℕ) (cover : L ones ≤ ∑ z ∈ S, L (point z))
    (each : ∀ z ∈ S, L (point z) ≤ U * M z) (F : Cont) :
    L F ≤ U * dot S M F := by
  have d : dot S (fun z => L (point z)) ones = ∑ z ∈ S, L (point z) := by
    simp [dot, atTarget, ones]
  have rest : L (outside S ones) = 0 := by
    rw [h.partition S ones, d] at cover
    omega
  rw [h.partition S F, h.vanish S rest F, add_zero]
  unfold dot
  rw [Finset.mul_sum]
  refine sum_le_sum fun z hz => ?_
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (each z hz)

end Scatter
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752
