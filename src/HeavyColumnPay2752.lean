import HeavyColumnCharge2752

namespace Uniform2752.Heavy.Middle
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace GuardPower.Exchange


open _root_.Short2755.Primary.RootGame.Alias29
open Contacts PhysicalRanks Reentry
open _root_.Alias29.Digest (Ticket)
set_option maxRecDepth 14000

variable {L : Type} [Fintype L] [DecidableEq L] {c n : ℕ} (k : Fin 3)
  (w : ((Unit ⊕ L) → Ticket) → ℚ) (d : Fin n → ↥shifts)
  (G : ListKey L c n → ChargeAt k (Unit ⊕ L))

theorem charge_pay (h : Covers k w d G) (v : (Unit ⊕ L) → Ticket) (g : Fin n → L)
    (use : useful (helper k v) (target k v) g d) :
    w v ≤ charge k d G v g := by
  by_cases pos : 0 < w v
  · have size := h.size v pos (useful_guard d use)
    obtain ⟨e,he,home,eq⟩ := canonical_ok (n:=n) (centers k v) size g use.1
      (outside k v d use)
    subst g
    have one := tested_eq k (names e) (target k v).x d (positioned k v e d home use)
    rw [if_pos (selected k v e d home use),translate] at one
    unfold charge
    refine le_trans ?_ (single_le_sum (f:=fun f : ListKey L c n =>
      if extra f = extra e then raw k (names f) (G f) (testColumn 0 d) v else 0)
      (fun f hf => ite_nonneg (raw_pos k w d G h f hf v) le_rfl) he)
    rw [if_pos rfl]
    change w v ≤ observed k (G e) v * testColumn 0 d
      ((drawAll k (Unit ⊕ L) v).2.2.2 ∘ names e)
    rw [one,mul_one]
    exact h.pays e he v pos home use
  exact (not_lt.mp pos).trans (charge_nn k w d G h v g)

theorem charge_sum (v : (Unit ⊕ L) → Ticket) :
    ∑ g, charge k d G v g =
      ∑ e ∈ canonical (L:=L) c n, raw k (names e) (G e) (testColumn 0 d) v := by
  unfold charge
  rw [sum_comm]
  simp

#print axioms charge_pay
#print axioms charge_sum
end GuardPower.Exchange
end
end Uniform2752.Heavy.Middle
