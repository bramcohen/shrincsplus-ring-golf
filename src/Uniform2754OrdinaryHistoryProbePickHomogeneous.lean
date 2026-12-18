import Uniform2754OrdinaryHistoryProbePickUnitInvoice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Assignment

theorem homogeneous {X : Type} (K : (X → ℚ) → ℚ)
    (linear : ∀ {Y : Type} (s : Finset Y) (g : Y → X → ℚ),
      K (fun d => ∑ i ∈ s,g i d) = ∑ i ∈ s,K (g i))
    {c : ℚ} (hc : 0 ≤ c) (g : X → ℚ) :
    K (fun d => c*g d) = c*K g := by
  have nat (n : ℕ) (f : X → ℚ) : K (fun d => (n:ℚ)*f d) = n*K f := by
    simpa only [sum_const,card_range,nsmul_eq_mul] using linear (range n) (fun _ => f)
  have den : 0 < (c.den:ℚ) := Nat.cast_pos.mpr c.den_pos
  have eq : (c.num:ℚ) = c*c.den := (div_eq_iff den.ne').mp (Rat.num_div_den c)
  have pos : 0 ≤ c.num := by
    have : (0:ℚ) ≤ c.num := eq.symm ▸ mul_nonneg hc den.le
    exact_mod_cast this
  have rep : (c.den:ℚ)*c = c.num.toNat := by
    rw [mul_comm,←eq,←Int.cast_natCast,Int.toNat_of_nonneg pos]
  apply mul_left_cancel₀ den.ne'
  rw [←nat,←mul_assoc,rep]
  simp only [←mul_assoc,rep,nat]

#print axioms homogeneous
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
