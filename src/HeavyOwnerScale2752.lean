import HeavyOwnerSchedule2752
import HeavySinks2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff.Histories
open Words
attribute [local irreducible] Finset.univ
set_option maxRecDepth 16000

namespace Target.Owners
open GuardPower.Exchange PhysicalRanks
variable {q : ℕ} (k : Fin 3)

open Donor
open _root_.Uniform2752.Heavy.Middle.Contact (Plan bits)

theorem unit_witness {Y : Type} (p : Y → Path) (m : Y → ℚ) (W : Finset Y) (D : ℕ)
    (u : ℚ) (nn : ∀ y, 0 ≤ m y) (h : ∑ y ∈ W, m y ≤ u) :
    witnessed p m W D u := by
  refine Or.inr ⟨D,u,[],le_rfl,?_,trivial,by simp⟩
  intro V sub _
  rw [Nat.sub_self,pow_zero,mul_one]
  exact (sum_le_sum_of_subset_of_nonneg sub (fun y _ _ => nn y)).trans h

theorem scale (m : Fin q → ℕ) (p : Plan) (L : ℕ)
    (size : L + ∑ z, (p z).extra ≤ ∑ i, m i) :
    (∏ i, (1/2 : ℚ)^(m i)) ≤ bits p / 2^L := by
  rw [bits,prod_pow_eq_pow_sum,prod_pow_eq_pow_sum]
  simp only [div_pow,one_pow,← div_mul_eq_div_div,← pow_add,add_comm (∑ z, (p z).extra)]
  exact div_le_div_of_nonneg_left zero_le_one (by positivity)
    (pow_le_pow_right₀ (by norm_num) size)

variable (x : Core k) (S : Finset (Fin q))
  {M X : Type} {n : ℕ} (v : Fin n → Donor.Contact M (Fin q) X) (s : M)

theorem paid (f : Fin n → Fin q) (i : Fin q) (tested : Bool)
    (W : Finset (Tape k)) (m : ℕ) (sub : W ⊆ supportSet k x S i)
    (h : Schedule k S i tested W (charges v s f i) m) :
    witnessed (path k) (μ k S i) W (tapeHorizon tested)
      (labelPrice v s f i * (1/2:ℚ)^m) := by
  apply unit_witness _ _ _ _ _ (fun _ => by unfold μ; positivity)
  have b := schedule_mass k x S i tested W sub h
  rw [charges_prod] at b
  simpa only [div_pow,one_pow,mul_one_div] using b

end Target.Owners

#print axioms Target.Owners.unit_witness
#print axioms Target.Owners.scale
#print axioms Target.Owners.paid
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
