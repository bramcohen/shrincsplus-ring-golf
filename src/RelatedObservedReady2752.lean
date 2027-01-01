import SignPathPointers

/-! Entry 57 (census 9.3.3): synchronized descent with separate pointers.
See docs/reduction/TicketPaths2752.md. -/
namespace Alias29.U2752.Signer.Scan.PathWire
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Lower (Pairs children Cell)
open Stores.OwnerOffer (Entry Pair regs)
open OwnerPath (top chosen sibling bit)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

theorem Ready2752.RelatedObserved.checked
    (k : Fin 4) (r : Nat) (s t : MachineState)
    (R : Nat → Word → Word → Prop)
    (first : R (top (owner k)) (s.getReg .x17) (t.getReg .x17))
    (second : R (top (owner k)) (s.getReg .x18) (t.getReg .x18))
    (down : ∀ j < top (owner k), ∀ a b, R (j+1) a b →
      R j (children s a).1 (children t b).1 ∧
      R j (children s a).2 (children t b).2) :
    ∀ j ≤ top (owner k),
      R j (chosen r j (observed k r s)) (chosen r j (observed k r t)) ∧
      R j (sibling r j (observed k r s)) (sibling r j (observed k r t)) := by
  have step : ∀ d, ∀ j ≤ top (owner k), top (owner k) - j = d →
      R j (chosen r j (observed k r s)) (chosen r j (observed k r t)) ∧
      R j (sibling r j (observed k r s)) (sibling r j (observed k r t)) := by
    intro d
    induction d with
    | zero =>
      intro j hj hd
      have htop : j = top (owner k) := by omega
      subst htop
      have both : R (top (owner k)) (observed k r s (top (owner k))).1
          (observed k r t (top (owner k))).1 ∧
        R (top (owner k)) (observed k r s (top (owner k))).2
          (observed k r t (top (owner k))).2 := by
        rw [observed_top k r s, observed_top k r t]
        exact ⟨first, second⟩
      by_cases hb : bit r (top (owner k)) = 0
      · simp only [chosen, sibling, if_pos hb]
        exact both
      · simp only [chosen, sibling, if_neg hb]
        exact both.symm
    | succ d ih =>
      intro j hj hd
      have hlt : j < top (owner k) := by omega
      have prev := (ih (j + 1) hlt (by omega)).1
      have both : R j (observed k r s j).1 (observed k r t j).1 ∧
        R j (observed k r s j).2 (observed k r t j).2 := by
        rw [← observed_next (s := s) hlt, ← observed_next (s := t) hlt]
        exact down j hlt _ _ prev
      by_cases hb : bit r j = 0
      · simp only [chosen, sibling, if_pos hb]
        exact both
      · simp only [chosen, sibling, if_neg hb]
        exact both.symm
  intro j hj
  exact step (top (owner k) - j) j hj rfl

#print axioms Ready2752.RelatedObserved.checked
end Alias29.U2752.Signer.Scan.PathWire
