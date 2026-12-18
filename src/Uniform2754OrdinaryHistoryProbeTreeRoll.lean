import Uniform2754OrdinaryHistoryProbeTreeShift
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Tree
local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {w : Path} {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {t : ℕ} {S : Finset Probe}

variable {N : Type} [Fintype N] (c : N → PhysicalRanks.Column) (j : N → J)
    (lo : 36 ≤ t) (hi : t<44)
    (keep : ∀ ys ∈ words (45-t),Probe.later t ys ∈ S)
    (R : Finset Probe)

variable [DecidableEq J] (j0 : J)

def roll (t r : ℕ) (K : Finset Probe → ℚ → ℚ) :=
  ∑ k ∈ range (r+1),run (45-t) k fun p =>
    let x := chooseTree (45-t) p
    ∑ i ∈ range (k+1),(-1:ℚ)^(k-i) * (k.choose i:ℚ) *
      K (family t (paths x)) (blocked x - (i:ℚ))

def weight (k i : ℕ) := (-1:ℚ)^(k-i) * (k.choose i:ℚ)

theorem delta (r m : ℕ) (a g : ℚ) :
    (∑ k ∈ range (r+1),(m.choose k:ℚ) *
      ∑ i ∈ range (k+1),weight k i * ((a+(m-(i:ℚ)))^r * g)) = a^r * g := by
  have h := truncated (a+m) m r
  rw [add_sub_cancel_right] at h
  rw [h,sum_mul]
  apply sum_congr rfl
  intro k _
  rw [basisValue,mul_assoc,sum_mul]
  congr 1
  apply sum_congr rfl
  intro i _
  simp only [weight,←add_sub_assoc,mul_assoc]

theorem rollEq (t r : ℕ) (K : Finset Probe → ℚ → ℚ)
    (f : SetOfPaths → ℚ) (h : ∀ x ∈ all (45-t),∀ k i : ℕ,i ≤ k → k ≤ r →
      let y := chooseTree (45-t) (wire x)
      K (family t (paths y)) (blocked y-(i:ℚ)) = K (family t (paths x)) (blocked x-(i:ℚ)))
    (row : ∀ x ∈ all (45-t),∑ k ∈ range (r+1),((blocked x).choose k:ℚ) *
        ∑ i ∈ range (k+1),weight k i * K (family t (paths x)) (blocked x-(i:ℚ)) = f (paths x)) :
    roll t r K = ∑ U ∈ (words (45-t)).powerset,(-1:ℚ)^U.card * f U := by
  rw [roll,runEq,signed]
  simp only [aggregate,unit,single]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  rw [←row x hx,mul_sum]
  apply sum_congr rfl
  intro k hk
  rw [mul_assoc]
  refine congrArg (fun z : ℚ => (-1:ℚ)^count x * (((blocked x).choose k:ℚ) * z)) ?_
  apply sum_congr rfl
  intro i hi
  exact congrArg (fun z => weight k i * z)
    (h x hx k i (Nat.le_of_lt_succ (mem_range.mp hi)) (Nat.le_of_lt_succ (mem_range.mp hk)))
#print axioms rollEq
end Tree
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
