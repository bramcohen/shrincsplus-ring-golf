import Uniform2754OrderedSurvivors
import Uniform2754ChainOrderedProofRoles
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial PhysicalRanks Reentry.Paired

namespace Continuing
variable {s : ℕ}

namespace Survival
variable {p : Fin 44} {d g l : ℕ}


variable {X : Type} {V U : Finset X} {M : ℚ} {u b : ℕ}

def booked (a : X → Path) (U : Finset X) (s u : ℕ) (M : ℚ) :=
  Sparse a blank U (s+u) M

theorem release (a : X → Path) (old : booked a U s u M) (sub : V ⊆ U)
    (endpoints : ∀ i ∈ V, ∀ j ∈ V, (a i).site (s+u) = (a j).site (s+u))
    (agree : ∀ i ∈ V, ∀ j ∈ V, (a i).site (s+b) = (a j).site (s+b))
    (span : b ≤ 4) (top : s+b ≤ 44) :
    booked a V (s+b) (u-b) (M / 2^(b-u)) := by
  unfold booked at *
  rcases le_total b u with h|h
  · rw [show s+b+(u-b) = s+u by omega,Nat.sub_eq_zero_of_le h,pow_zero,div_one]
    exact fun A hv eq => old A (hv.trans sub) eq
  have eq : s+u+(b-u) = s+b := by omega
  rw [Nat.sub_eq_zero_of_le h,Nat.add_zero,←eq]
  exact survivors a old sub endpoints (by rw [eq];exact agree) (by omega) (by omega)

theorem balance (M : ℚ) (b u : ℕ) :
    (M / 2^(b-u)) / 2^min b u = M / 2^b := by
  rw [div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv,mul_assoc,←mul_inv,←pow_add,
    show b-u+min b u=b by omega]

theorem block (a : X → Path) (old : booked a U s u M) (sub : V ⊆ U)
    (endpoints : ∀ i ∈ V, ∀ j ∈ V, (a i).site (s+u) = (a j).site (s+u))
    (agree : ∀ i ∈ V, ∀ j ∈ V, (a i).site (s+4) = (a j).site (s+4))
    (top : s+4 ≤ 44) :
    booked a V (s+4) (u-4) (M / 2^(4-u)) ∧
      (M / 2^(4-u)) / 2^min 4 u = M / 16 := by
  refine ⟨release a old sub endpoints agree le_rfl top,?_⟩
  rw [balance]
  norm_num
#print axioms block
end Survival
end Continuing
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
