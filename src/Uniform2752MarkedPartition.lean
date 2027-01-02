import Uniform2752MarkedLabels

set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Reentry.MiddleBand
open Finset Contacts Paths Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section

variable {q : ℕ}

set_option maxRecDepth 12000

def survivors (k : Fin 3) (a : Bucket q) (r : Ticket) (b : Fin 9) :=
  (centers k a r b 4).card

def departures (k : Fin 3) (a : Bucket q) (r : Ticket) (b : Fin 9) :=
  ∑ i ∈ range 4, (centers k a r b i \ centers k a r b (i+1)).card

theorem exit_balance (k : Fin 3) (a : Bucket q) (r : Ticket) (b : Fin 9) :
    entering (physical k q) a r b + arrivals (physical k q) a r b =
      survivors k a r b + departures k a r b := by
  rw [entering_eq,arrivals_eq]
  exact flow (centers k a r b) (central_run _ _ _) 4 le_rfl

theorem adjusted_eq (k : Fin 3) (a : Bucket q) (r : Ticket) (b : Fin 9) :
    adjusted k a r b (survivors k a r b) = departures k a r b -
      (if k.val = 0 ∧ b.val = 0 then 2 else 0) := by
  rw [adjusted,exit_balance,Nat.add_sub_cancel_left]

def retained (k : Fin 3) (sweep : Bool) (a : Bucket q) (r : Ticket) : Prop :=
  if sweep then sweepAllowed (physical k q) a r else allowed (physical k q) a r

def atPeak (k : Fin 3) (sweep extra : Bool) (e : ℕ) (a : Bucket q) (r : Ticket) : Prop :=
  retained k sweep a r ∧
    bracket (endpoints sweep extra) (peak k a r (survivors k a r)) e

theorem partition (k : Fin 3) (sweep extra : Bool) (E : Bucket q → Ticket → Prop) :
    prob q (fun a r => E a r ∧ retained k sweep a r) =
      ∑ e ∈ endpoints sweep extra, prob q (fun a r => E a r ∧ atPeak k sweep extra e a r) := by
  rw [← prob_sum q (endpoints sweep extra) (fun e a r => E a r ∧ atPeak k sweep extra e a r)]
  unfold prob
  refine congrArg avg (funext fun a => congrArg avg (funext fun r => ?_))
  by_cases h : E a r ∧ retained k sweep a r
  · obtain ⟨e,⟨he,paid⟩,one⟩ := peak_bracket k a r sweep extra h.2 (survivors k a r)
    rw [sum_eq_single_of_mem e he]
    · exact (if_pos h).trans (if_pos (show E a r ∧ atPeak k sweep extra e a r from
        ⟨h.1,h.2,paid⟩)).symm
    · intro f hf ne
      exact if_neg (fun h' => ne (one f ⟨hf,h'.2.2⟩))
  · rw [show Masks.ind (E a r ∧ retained k sweep a r) = 0 from if_neg h]
    exact (sum_eq_zero (fun _ _ => if_neg (fun h' => h ⟨h'.1,h'.2.1⟩))).symm

theorem date_partition (k : Fin 3) (extra : Bool) (J : Finset ℕ) :
    (∑ j ∈ J, prob q (fun a r => deepAt j k q a r ∧ allowed (physical k q) a r)) =
      ∑ e ∈ endpoints false extra, ∑ j ∈ J,
        prob q (fun a r => deepAt j k q a r ∧ atPeak k false extra e a r) := by
  rw [sum_comm]
  exact sum_congr rfl fun j _ => partition k false extra (deepAt j k q)

theorem capped_middle (k : Fin 3) (extra : Bool) {w t : ℚ} (hw : 0 ≤ w)
    (price : ℕ → ℚ)
    (localCap : ∀ e ∈ endpoints false extra, w *
      (∑ j ∈ Ico 26 36, prob q (fun a r => deepAt j k q a r ∧ atPeak k false extra e a r))
        ≤ price e)
    (budget : ∑ e ∈ endpoints false extra, price e ≤ t) :
    w * (∑ j ∈ Ico 26 36, prob q (deepAt j k q)) ≤ t + w * charge k q := by
  apply unrestricted (physical_counts k q) hw
  rw [date_partition k extra,mul_sum]
  exact (sum_le_sum localCap).trans budget

end
end Short2755.Primary.RootGame.Alias29.Reentry.MiddleBand
