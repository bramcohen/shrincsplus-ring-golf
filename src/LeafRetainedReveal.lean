import LeafRetainedTree

/-! The HT3 reveal's slot number and all three loaded fields match
the values recorded at the actual earlier signer mark instruction. -/

namespace Alias29.U2752.Retained
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 1100000

variable {h : Hash} {s t u entry out : MachineState} {n i f : Nat}

/-- Equality only at valid split-bank records, including individual
high words for addresses four bytes into an aligned doubleword. -/
def Kept (s t : MachineState) := ∀ i < 389340, read t i = read s i

theorem Kept.refl (s : MachineState) : Kept s s := fun _ _ => rfl

theorem Kept.trans (a : Kept s u) (b : Kept u t) : Kept s t :=
  fun i hi => (b i hi).trans (a i hi)

theorem Kept.of_frame (frame : ∀ p, Bank p → t.getMem p = s.getMem p) : Kept s t :=
  fun _ hi => same frame hi

theorem Kept.below {lo hi : Nat} (frame : Reveal.Frame s t lo hi)
    (bound : hi ≤ 0x830000) : Kept s t :=
  .of_frame (fun p hp => frame p (.inr (bound.trans hp.1)))

def selectedLeaf (entry : MachineState) := (entry.getMem 0x1100).toNat
def selectedStep (entry : MachineState) (i : Nat) :=
  LeafMark.last i - (Reveal.digit entry i).toNat

theorem offset_eq (entry : MachineState) (f i : Nat) :
    Reveal.Top.mark f i entry = LeafMark.index f i (selectedStep entry i) := by
  unfold Reveal.Top.mark Reveal.Top.offset Reveal.Top.width LeafMark.index selectedStep LeafMark.last
  split <;> rfl

theorem read_eq (entry : MachineState) (f i : Nat) :
    Reveal.Top.value f i entry = read entry (LeafMark.index f i (selectedStep entry i)) := by
  rw [Reveal.Top.value, offset_eq]
  rfl

/-- A caller connecting a longer path need only preserve the fields
for the 22 actually selected marks. -/
def SelectionsKept (t entry : MachineState) := ∀ i < 22,
  read entry (Reveal.Top.mark (selectedLeaf entry) i entry) =
    read t (Reveal.Top.mark (selectedLeaf entry) i entry)

theorem Kept.selections (kept : Kept t entry) (hl : selectedLeaf entry < 412) :
    SelectionsKept t entry := by
  intro i hi
  rw [offset_eq]
  exact kept _ (LeafMark.index_lt hl hi (Nat.sub_le _ _))

/-- Locate the actual register state for one revealed record. -/
theorem selected (marks : Range h s t 0 389340 n)
    (kept : SelectionsKept t entry) (hl : selectedLeaf entry < 412) (hi : i < 22) :
    ∃ v, Visit h s t n (selectedLeaf entry) i (selectedStep entry i) v ∧
      Reveal.Top.value (selectedLeaf entry) i entry = live v := by
  have eq := kept i hi
  rw [offset_eq] at eq
  obtain ⟨v,visit,record⟩ := all_marks marks hl hi
    (show selectedStep entry i ≤ LeafMark.last i from Nat.sub_le _ _)
  exact ⟨v,visit,(read_eq _ _ _).trans (eq.trans record)⟩

def Revealed (h : Hash) (s t : MachineState) (n : Nat) (entry out : MachineState) :=
  ∀ i < 22, ∃ v, Visit h s t n (selectedLeaf entry) i (selectedStep entry i) v ∧
    Reveal.Written out (0x70a80+24*i) (live v)

/-- Also applies when the copy postcondition has been carried forward
by another signer path proof. -/
theorem copied (marks : Range h s t 0 389340 n) (kept : SelectionsKept t entry)
    (hl : selectedLeaf entry < 412) (words : ∀ i < 22,
      Reveal.Written out (0x70a80+24*i) (Reveal.Top.value (selectedLeaf entry) i entry)) :
    Revealed h s t n entry out := by
  intro i hi
  obtain ⟨v,visit,eq⟩ := selected marks kept hl hi
  exact ⟨v,visit,eq ▸ words i hi⟩

/-- The 563 instructions of the actual HT3 reveal. The retained values
are supplied by the leaf trace, without a premise on their contents. -/
theorem run (marks : Range h s t 0 389340 n) (kept : SelectionsKept t entry)
    (pc : entry.pc = 0x1d68) (base : entry.getReg .x2 = 0x18d0)
    (hl : selectedLeaf entry < 412)
    (digits : ∀ i < 22, (Reveal.digit entry i).toNat < Reveal.Top.width i) :
    ∃ out, Steps Signer.image entry 563 566 out ∧ out.pc = 0x1e00 ∧
      out.getReg .x2 = 0x18d0 ∧ Reveal.Frame entry out 0x70a80 0x70c90 ∧
      Kept entry out ∧ Revealed h s t n entry out := by
  obtain ⟨out,trace,done,stack,frame,words⟩ := Reveal.Top.run pc base hl digits
  exact ⟨out,trace,done,stack,frame,Kept.below frame (by decide),copied marks kept hl words⟩

end Alias29.U2752.Retained
