import HeavyOwnerSupport2752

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

variable (S : Finset (Fin q))

def choices (i : Fin q) : ℕ := if i ∈ S then 1 else Event.width k - 1

def μ (i : Fin q) (_ : Tape k) : ℚ := 1 / ((choices k S i : ℚ) * 2^45)

def probSet (q c : ℕ) : ℚ :=
  ((Event.width k - 1 : ℕ) : ℚ)^(q-c) / (Event.width k : ℚ)^q

theorem choices_prod :
    (∏ i, (choices k S i : ℚ)) = ((Event.width k - 1 : ℕ) : ℚ)^(q-S.card) := by
  have e (i : Fin q) : (choices k S i : ℚ) =
      if i ∈ univ \ S then ((Event.width k - 1 : ℕ) : ℚ) else 1 := by
    by_cases hi : i ∈ S <;> simp [choices,hi]
  simp_rw [e]
  rw [← prod_filter,filter_mem_eq_inter,univ_inter,prod_const,card_sdiff_of_subset (subset_univ _),
    card_univ,Fintype.card_fin]

theorem width_big : 1 < Event.width k := by fin_cases k <;> decide

theorem mass_eq (a : Fin q → Tape k) :
    probSet k q S.card * (∏ i, μ k S i (a i)) =
      1 / (Fintype.card (Fin q → Tape k) : ℚ) := by
  have h : 0 < ((Event.width k - 1 : ℕ) : ℚ) := by
    exact_mod_cast Nat.sub_pos_of_lt (width_big k)
  have size : Fintype.card (Tape k) = Event.width k * 2^45 := by
    rw [Tape,Fintype.card_prod,coreSize,Fintype.card_bool,pow_succ (2:ℕ) 44,mul_assoc]
  simp only [μ,prod_div_distrib,prod_const_one,prod_mul_distrib,choices_prod,
    prod_const,card_univ,Fintype.card_fin,Fintype.card_fun,size,Nat.cast_pow,Nat.cast_mul,
    Nat.cast_ofNat,probSet,mul_pow]
  rw [div_mul_div_comm,← mul_assoc,mul_comm ((Event.width k : ℚ)^q),
    mul_assoc,mul_div_mul_left _ _ (by positivity)]

end Target.Owners

#print axioms Target.Owners.choices_prod
#print axioms Target.Owners.width_big
#print axioms Target.Owners.mass_eq
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
