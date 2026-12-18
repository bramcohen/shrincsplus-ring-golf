import Uniform2754OrdinaryHistoryProbeTreeCost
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
def coneOf (x : Site) (n : ℕ) (y : Site) :=
  ∃ k : ℕ,k < 2^n ∧ y.val=(x.val*2^n+k)%2049

theorem here (x : Site) : coneOf x 0 x := by
  exact ⟨0,by decide,by simp [Nat.mod_eq_of_lt x.isLt]⟩

variable {x y : Site} {n : ℕ}

theorem stepDown (h : coneOf x n y) (b : Bool) :
    coneOf x (n+1) (step y b) := by
  obtain ⟨k,u,e⟩ := h
  have m : b.toNat ≤ 1 := by cases b <;> decide
  refine ⟨2*k+b.toNat,by rw [pow_succ];omega,?_⟩
  simp only [step,e,pow_succ]
  rw [show x.val*(2^n*2)+(2*k+b.toNat)=2*(x.val*2^n+k)+b.toNat by ring]
  simp only [Nat.add_mod,Nat.mul_mod,Nat.mod_mod]

theorem stepUp {b : Bool} (h : coneOf (step x b) n y) :
    coneOf x (n+1) y := by
  obtain ⟨k,u,e⟩ := h
  refine ⟨b.toNat*2^n+k,by cases b <;> simp [pow_succ] <;> omega,?_⟩
  simp only [step] at e
  rw [e,pow_succ,show x.val*(2^n*2)+(b.toNat*2^n+k) =
      (2*x.val+b.toNat)*2^n+k by ring]
  simp only [Nat.add_mod,Nat.mul_mod,Nat.mod_mod]

theorem separate {b : Bool} (k : n≤9) (h : coneOf (step x b) n y)
    (g : coneOf (step x (!b)) n y) : False := by
  have eq (r : Bool) (h : coneOf (step x r) n y) :
      ∃ j : ℕ,j < 2^n ∧ y.val=(2*x.val*2^n+r.toNat*2^n+j)%2049 := by
    obtain ⟨j,l,e⟩ := h
    refine ⟨j,l,?_⟩
    simp only [step] at e
    rw [e,←add_mul];simp only [Nat.add_mod,Nat.mul_mod,Nat.mod_mod]
  obtain ⟨j,l,e⟩ := eq b h
  obtain ⟨m,u,f⟩ := eq (!b) g
  have s : 2^n ≤ (512:ℕ) := Nat.pow_le_pow_right (by decide) k
  cases b <;> simp only [Bool.not_true,Bool.not_false,Bool.toNat_true,
    Bool.toNat_false,one_mul,zero_mul] at e f <;> omega
#print axioms separate
end Tree
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
