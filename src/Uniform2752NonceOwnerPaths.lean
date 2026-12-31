import Uniform2752NonceOwnerObserved

/-! See IssuedPaths2752 and TicketPaths2752. -/
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open OwnerPath (top chosen sibling)
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

namespace Alias29.U2752.Signer.Scan.PathWire
open Lower (children)

theorem related_observed (k : Fin 4) (r : Nat) (s t : MachineState)
    (R : Nat → Word → Word → Prop)
    (first : R (top (owner k)) (s.getReg .x17) (t.getReg .x17))
    (second : R (top (owner k)) (s.getReg .x18) (t.getReg .x18))
    (down : ∀ j < top (owner k), ∀ a b, R (j+1) a b →
      R j (children s a).1 (children t b).1 ∧
      R j (children s a).2 (children t b).2) :
    ∀ j ≤ top (owner k),
      R j (chosen r j (observed k r s)) (chosen r j (observed k r t)) ∧
      R j (sibling r j (observed k r s)) (sibling r j (observed k r t)) := by
  intro j le
  suffices walk : ∀ d n : Nat, n+d = top (owner k) →
      R n (chosen r n (observed k r s)) (chosen r n (observed k r t)) ∧
      R n (sibling r n (observed k r s)) (sibling r n (observed k r t)) from
    walk (top (owner k)-j) j (by omega)
  intro d
  induction d with
  | zero =>
    intro n eq
    have hn : n = top (owner k) := eq
    subst n
    simp only [chosen,sibling,observed_top]
    split
    · exact ⟨first,second⟩
    · exact ⟨second,first⟩
  | succ d ih =>
    intro n eq
    have lt : n < top (owner k) := by omega
    have step := down n lt _ _ (ih (n+1) (by omega)).1
    rw [observed_next (s := s) lt,observed_next (s := t) lt] at step
    simp only [chosen,sibling]
    split
    · exact step
    · exact step.symm

#print axioms related_observed
end Alias29.U2752.Signer.Scan.PathWire

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.OwnerRead
open PathWire (owner observed)

def Together (d : ℕ) (s t : MachineState) (j : ℕ) (a b : Word) : Prop :=
  j ≤ d ∧ ∃ w : List Bool, w.length + j = d + 1 ∧ ptr s w = a ∧ ptr t w = b

theorem togetherDown {d j : ℕ} {s t : MachineState} {a b : Word}
    (h : Together d s t (j+1) a b) :
    Together d s t j (Lower.children s a).1 (Lower.children t b).1 ∧
    Together d s t j (Lower.children s a).2 (Lower.children t b).2 := by
  obtain ⟨le,w,len,rfl,rfl⟩ := h
  have pos : 1 ≤ w.length := by omega
  constructor
  · refine ⟨by omega,w ++ [false],?_,?_,?_⟩
    · rw [List.length_append,List.length_singleton]; omega
    · exact ptr_append s pos false
    · exact ptr_append t pos false
  · refine ⟨by omega,w ++ [true],?_,?_,?_⟩
    · rw [List.length_append,List.length_singleton]; omega
    · exact ptr_append s pos true
    · exact ptr_append t pos true

theorem pairedWords (K : Fin 4) (r : ℕ) (s t i u : MachineState)
    (same : ∀ w : List Bool, 1 ≤ w.length → w.length ≤ top (owner K)+1 →
      PathWire.words i (ptr s w) = PathWire.words u (ptr t w))
    (q : ℕ) (le : q ≤ top (owner K)) :
    PathWire.ownerNode K r (observed K r s) i q =
      PathWire.ownerNode K r (observed K r t) u q := by
  let d := top (owner K)
  have left : Together d s t d (s.getReg .x17) (t.getReg .x17) :=
    ⟨le_rfl,[false],by rw [List.length_singleton]; omega,rfl,rfl⟩
  have right : Together d s t d (s.getReg .x18) (t.getReg .x18) :=
    ⟨le_rfl,[true],by rw [List.length_singleton]; omega,rfl,rfl⟩
  have both := PathWire.related_observed K r s t (Together d s t) left right
    (fun _ _ _ _ h => togetherDown h) (d-q) (Nat.sub_le _ _)
  obtain ⟨_,w,len,h₁,h₂⟩ := both.2
  have eq := same w (by omega) (by unfold d at len; omega)
  rw [h₁,h₂] at eq
  exact eq

#print axioms togetherDown
#print axioms pairedWords
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.OwnerRead
