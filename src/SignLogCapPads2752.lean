import SignHeadCells
import SignTopTokens
import SignSelectedSetup

/-! See docs/reduction/SignLogCapPads2752.md. -/
namespace Alias29.U2752.LogCap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.Images.FieldTree (Node)
open Signer.Scan
set_option autoImplicit false

def PadWord (x : Word) : Prop :=
  x ∈ Attached.Route.HeadTrail.pads ∨ ∃ i : Fin 36, x = PathWire.pad i

def PadZero (s : MachineState) : Prop := ∀ x, PadWord x → s.getMem x = 0

def RootQuotientWord (x : Word) : Prop := x ∈ [5008,5016,5024,5032]

def PackWord (x : Word) : Prop := PadWord x ∨ RootQuotientWord x

def StoredRoot (tree s : MachineState) (mark : Uniform2752.Digest.Mark) : Prop :=
  ∃ p : Node × Node, (mark = Signer.TopTokens.mark p ∧ chosenPair tree = p) ∧ Signer.TopTokens.Stored s p ∧
    Top.quotient p.1 < 2^62 * 190214365 ∧ Top.quotient p.2 < 2^62 * 190214365

theorem PadWord.bounds {x : Word} (hx : PadWord x) :
    x.toNat = 0x70010 ∨ (0x70c98 ≤ x.toNat ∧ x.toNat < 0x710e0) := by
  rcases hx with head|⟨i,rfl⟩
  · simp only [Attached.Route.HeadTrail.pads,List.mem_cons,List.not_mem_nil,or_false] at head
    rcases head with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · rw [PathWire.pad_nat]
    omega

theorem PackWord.bounds {x : Word} (hx : PackWord x) :
    (5008 ≤ x.toNat ∧ x.toNat < 5040) ∨ x.toNat = 0x70010 ∨
      (0x70c98 ≤ x.toNat ∧ x.toNat < 0x710e0) := by
  rcases hx with pad|root
  · exact .inr pad.bounds
  · simp only [RootQuotientWord,List.mem_cons,List.not_mem_nil,or_false] at root
    rcases root with rfl|rfl|rfl|rfl <;> decide

theorem StoredRoot.transfer {tree s t : MachineState} {mark : Uniform2752.Digest.Mark}
    (d : StoredRoot tree s mark)
    (keep : ∀ x : Word, x ∈ [4992,5000] ∨ RootQuotientWord x → t.getMem x = s.getMem x) :
    StoredRoot tree t mark := by
  obtain ⟨p,e,a,l,r⟩ := d
  refine ⟨p,e,⟨?_,?_,?_,?_⟩,l,r⟩
  · rw [keep 4992 (.inl (by decide))]
    exact a.left
  · rw [keep 5000 (.inl (by decide))]
    exact a.right
  · rw [keep 5008 (.inr (by unfold RootQuotientWord; decide)),
      keep 5016 (.inr (by unfold RootQuotientWord; decide))]
    exact a.leftQuotient
  · rw [keep 5024 (.inr (by unfold RootQuotientWord; decide)),
      keep 5032 (.inr (by unfold RootQuotientWord; decide))]
    exact a.rightQuotient

#print axioms PadWord.bounds
#print axioms PackWord.bounds
#print axioms StoredRoot
#print axioms StoredRoot.transfer
end Alias29.U2752.LogCap
