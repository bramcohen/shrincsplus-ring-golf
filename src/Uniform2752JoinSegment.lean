import Uniform2752JoinRoute

/-! Assemble the pairs in the order consumed by the lower path code.
The last pair is supplied by the caller, earlier ones by stored links. -/

namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000

def choose (p : Place) (l : Layer) (n : Nat) (z : Word × Word) :=
  if Lower.bit (lower l) (row p l) n = 0 then z.1 else z.2

def Good (z : Word × Word) :=
  (Lower.Cell z.1 ∧ 0xc0000 ≤ z.1.toNat) ∧ (Lower.Cell z.2 ∧ 0xc0000 ≤ z.2.toNat)

structure Segment (p : Place) (l : Layer) (s : MachineState)
    (n : Nat) (z : Word × Word) (pairs : Lower.Pairs) : Prop where
  top : pairs n = z
  good : ∀ i, i ≤ n → Good (pairs i)
  down : ∀ i, i < n → Lower.children s (choose p l (i+1) (pairs (i+1))) = pairs i

variable {p : Place} {l : Layer} {s : MachineState} {n : Nat} {z : Word × Word} {pairs : Lower.Pairs}

theorem Segment.push (good : Good z)
    (h : Segment p l s n (Lower.children s (choose p l (n+1) z)) pairs) :
    ∃ qs, Segment p l s (n+1) z qs := by
  let qs : Lower.Pairs := fun i => if i = n+1 then z else pairs i
  refine ⟨qs,by simp [qs],?_,?_⟩
  · intro i hi
    by_cases e : i = n+1
    · rw [show qs i = z by simp [qs,e]];exact good
    · rw [show qs i = pairs i by simp [qs,e]];exact h.good i (by omega)
  · intro i hi
    rw [show qs i = pairs i by simp [qs,show i ≠ n+1 by omega]]
    by_cases e : i = n
    · subst i
      rw [show qs (n+1) = z by simp [qs]]
      exact h.top.symm
    · rw [show qs (i+1) = pairs (i+1) by simp [qs,e]]
      exact h.down i (by omega)

theorem Segment.links (h : Segment p l s (depth p l) z pairs) :
    Links p l s z.1 z.2 := by
  have valid (i : Nat) (hi : i ≤ depth p l) :
      (Lower.Cell (Lower.chosen (lower l) (row p l) i pairs) ∧
        0xc0000 ≤ (Lower.chosen (lower l) (row p l) i pairs).toNat) ∧
      Lower.Cell (Lower.sibling (lower l) (row p l) i pairs) := by
    obtain ⟨a,b⟩ := h.good i hi
    unfold Lower.chosen Lower.sibling
    split
    · exact ⟨a,b.1⟩
    · exact ⟨b,a.1⟩
  exact ⟨pairs,(congrArg Prod.fst h.top).symm,(congrArg Prod.snd h.top).symm,
    ⟨fun i hi => (valid i hi).1.1,fun i hi => (valid i hi).2,h.down⟩,
    fun i hi => (valid (i+1) hi).1.2⟩

#print axioms Segment.links
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch
