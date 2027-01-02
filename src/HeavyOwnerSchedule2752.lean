import HeavyOwnerUnused2752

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
variable (x : Core k) (S : Finset (Fin q)) (i : Fin q)
  (tested : Bool) (W : Finset (Tape k))

inductive Schedule : List ℚ → ℕ → Prop where
  | pending (hi : i ∉ S) : Schedule [] 0
  | incoming (hi : i ∈ S) (u : ℕ) (hd : u ≤ tapeHorizon tested) (hf : fixed k 0 u W)
      (hs : List Hop) (ps : List ℚ) (rest : followsTape (path k) W (tapeHorizon tested) u hs)
      (cost : affords hs ps) : Schedule ps (u + reads hs)
  | first (hi : i ∉ S) (t u : ℕ) (y : Site) (ht : t ≤ u) (hd : u ≤ tapeHorizon tested)
      (atSite : ∀ a ∈ W, (path k a).site t = y) (hf : fixed k t u W) (p : ℚ)
      (pay : labelBudget (Event.width k) t ≤ p)
      (hs : List Hop) (ps : List ℚ) (rest : followsTape (path k) W (tapeHorizon tested) u hs)
      (cost : affords hs ps) : Schedule (p :: ps) ((u-t) + reads hs)

theorem schedule_mass {ps : List ℚ} {m : ℕ}
    (sub : W ⊆ supportSet k x S i) (h : Schedule k S i tested W ps m) :
    ∑ a ∈ W, μ k S i a ≤ ps.prod / 2^m := by
  cases h with
  | pending hi => simpa using unused k x S i W hi sub
  | incoming hi u hd hf hs ps rest cost =>
    refine (chain_price hs (run_cap k x S i tested W hi sub u hd hf) rest).trans ?_
    refine (mul_le_mul_of_nonneg_left (legs cost) (by positivity : (0:ℚ) ≤ 1/2^u)).trans_eq ?_
    rw [div_mul_div_comm,one_mul,pow_add]
  | first hi t u y ht hd atSite hf p pay hs ps rest cost =>
    refine witnessed_mass (first_witness (fun a : Tape k => a.1.1) x.1.isLt y.isLt
      (outside_cap k x S i tested hi) sub ht hd (fun _ _ => rfl)
      (fun a ha => fun e => off k x S i W hi sub a ha (Fin.ext e))
      (fun a ha => congrArg Fin.val (atSite a ha)) hf hs rest ?_)
    have np : 0 ≤ p := (le_trans (by norm_num : (0:ℚ) ≤ 1/2048)
      (le_max_left _ _)).trans pay
    rw [List.prod_cons,pow_add,← div_mul_div_comm]
    refine mul_le_mul (div_le_div_of_nonneg_right pay (by positivity)) (legs cost)
      (List.prod_nonneg ?_) (by positivity)
    intro a ha
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
    unfold Hop.price Leg.mass
    split <;> positivity

end Target.Owners

#print axioms Target.Owners.schedule_mass
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
