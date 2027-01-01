import HeavyOwnerBound2752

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

theorem shorten {Y K : Type} {p : Y → Path} {m : Y → ℚ} {key : Y → K}
    {V : Finset Y} {M : ℚ} (h : TapeCap p m key V 45 0 M) :
    TapeCap p m key V 44 0 M := by
  intro U sub same
  have a := tape_group h sub (fun y => (p y).dir 44) univ (fun _ _ => mem_univ _)
    (by
      intro x hx y hy e
      refine ⟨(same x hx y hy).1,?_⟩
      intro i hi hi'
      by_cases t : i = 44
      · exact t.symm ▸ e
      exact (same x hx y hy).2 i hi (by omega))
  rw [card_univ,Fintype.card_bool,Nat.cast_ofNat,Nat.sub_zero,pow_succ (2:ℚ) 44,
    ← mul_assoc,mul_comm (2:ℚ) M] at a
  exact le_of_mul_le_mul_right a (by norm_num : (0:ℚ) < 2)

variable (x : Core k) (S : Finset (Fin q)) (i : Fin q)

theorem cap45 :
    TapeCap (path k) (μ k S i) (fun a => a.1.1) (supportSet k x S i)
      45 0 (1 / (choices k S i : ℚ)) := by
  apply tape_initial _ (by positivity)
  · intro a _
    rw [μ,div_mul_eq_div_div]
    exact (div_mul_cancel₀ _ (by positivity : (2:ℚ)^45 ≠ 0)).le
  intro a _ b _ eq bits
  exact unique k a b eq bits

theorem cap (tested : Bool) :
    TapeCap (path k) (μ k S i) (fun a => a.1.1) (supportSet k x S i)
      (tapeHorizon tested) 0 (1 / (choices k S i : ℚ)) := by
  cases tested
  · exact cap45 k x S i
  exact shorten (cap45 k x S i)

theorem center_cap (tested : Bool) (hi : i ∈ S) :
    TapeCap (path k) (μ k S i) (fun _ => ()) (supportSet k x S i)
      (tapeHorizon tested) 0 1 := by
  have h := cap k x S i tested
  rw [choices,if_pos hi,Nat.cast_one,div_one] at h
  intro V sub e
  exact h V sub fun a ha b hb =>
    ⟨((mem_filter.mp (sub ha)).2.mpr hi).trans ((mem_filter.mp (sub hb)).2.mpr hi).symm,
      (e a ha b hb).2⟩

theorem outside_cap (tested : Bool) (hi : i ∉ S) :
    TapeCap (path k) (μ k S i) (fun a => a.1.1) (supportSet k x S i)
      (tapeHorizon tested) 0 (1 / ((Event.width k - 1 : ℕ) : ℚ)) := by
  simpa only [choices,if_neg hi] using cap k x S i tested

end Target.Owners

#print axioms Target.Owners.shorten
#print axioms Target.Owners.cap45
#print axioms Target.Owners.cap
#print axioms Target.Owners.center_cap
#print axioms Target.Owners.outside_cap
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
