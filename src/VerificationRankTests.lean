import VerificationStages

/-! The two digit-sum-sensitive register tests discussed in PR #58.
These are local contracts for a rank routine with x6 = 8V. The actual
image must show the fetched instructions, the entry registers and the
mapping from selected offsets to rows. No code addresses are assumed. -/

namespace Alias29.U2752.RankTests
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open VerifyPlan (candidate fallback)

def scaled (p : VerifyPlan) (i : Fin 4) : Word := BitVec.ofNat 64 (8 * p.digits i)
def oldSlot (p : VerifyPlan) (i : Fin 4) : Word := BitVec.ofNat 64 (9 * p.digits i) &&& 48#64
def oldClip (p : VerifyPlan) (i : Fin 4) : Bool := (scaled p i &&& 8#64) != 0#64

def slot (x8 x6 : Word) := ((x8 >>> (11 : Nat)) + x6) &&& 48#64
def clip (x6 : Word) := (x6 ||| 40#64) == x6

/-- The old test selects slot zero for both HT0 and HT2 and clips HT0.
Only the first digit of HT3 should be clipped. -/
theorem old_tests :
    oldSlot candidate 0 = 0 ∧ oldSlot candidate 2 = 0 ∧
    (∀ i, oldClip candidate i = decide (i = 0 ∨ i = 3)) ∧
    (∀ i, oldClip fallback i = decide (i = 3)) ∧
    (∀ i : Fin 4, oldSlot fallback i = [16,32,0,48].getD i.val 0) := by decide +kernel

theorem clip_test : ∀ i : Fin 4,
    clip (scaled candidate i) = decide (i = 3) ∧
    clip (scaled fallback i) = decide (i = 3) := by decide +kernel

/-- Bits 11 through 16 suffice. Carry into bit 4 of the sum is retained. -/
def low (x8 : Word) : BitVec 6 := (x8 >>> (11 : Nat)).setWidth 6
def lowSlot (k : BitVec 6) (x6 : Word) : Word :=
  0#58 ++ ((k + x6.setWidth 6) &&& 48#6)

theorem low_eq (x8 x6 : Word) : slot x8 x6 = lowSlot (low x8) x6 := by
  unfold lowSlot low slot
  rw [← BitVec.setWidth_add _ _ (by decide : 6 ≤ 64)]
  change _ = 0#58 ++ (BitVec.setWidth 6 _ &&& BitVec.setWidth 6 48#64)
  rw [← BitVec.setWidth_and, ← BitVec.and_setWidth_allOnes 58 6, BitVec.and_assoc]
  rfl

/-- Exact x8 windows for preserving the original slot assignment
16, 32, 0, 48. For HT0 only 56–63 works for *both* sums. -/
def window (i : Fin 4) (k : Nat) : Bool :=
  match i.val with
  | 0 => decide (56 ≤ k)
  | 1 => decide (k < 16)
  | 2 => decide (48 ≤ k)
  | _ => decide (8 ≤ k ∧ k < 24)

set_option maxHeartbeats 1200000 in
theorem windows : ∀ (i : Fin 4) (k : BitVec 6),
    (lowSlot k (scaled candidate i) = oldSlot fallback i ↔
      window i k.toNat = true ∨ (i = 0 ∧ k.toNat < 8)) ∧
    (lowSlot k (scaled candidate i) = oldSlot fallback i ∧
     lowSlot k (scaled fallback i) = oldSlot fallback i ↔ window i k.toNat = true) := by
  decide +kernel

theorem slot_test (i : Fin 4) (x8 : Word) :
    (slot x8 (scaled candidate i) = oldSlot fallback i ↔
      window i (low x8).toNat = true ∨ (i = 0 ∧ (low x8).toNat < 8)) ∧
    (slot x8 (scaled candidate i) = oldSlot fallback i ∧
     slot x8 (scaled fallback i) = oldSlot fallback i ↔ window i (low x8).toNat = true) := by
  simp only [low_eq]
  exact windows i (low x8)

def sel1 (s : MachineState) := execInstrBr s (.SRLI .x28 .x8 11)
def sel2 (s : MachineState) := execInstrBr (sel1 s) (.ADD .x28 .x28 .x6)
def sel3 (s : MachineState) := execInstrBr (sel2 s) (.ANDI .x28 .x28 48)

/-- One choice of temporary register. The image need only supply the three
fetches. The ordinary steps preserve x6 and x8 for subsequent use. -/
theorem select_steps {im : Image} {s : MachineState}
    (h1 : fetch im s = some (.base (.SRLI .x28 .x8 11)))
    (h2 : fetch im (sel1 s) = some (.base (.ADD .x28 .x28 .x6)))
    (h3 : fetch im (sel2 s) = some (.base (.ANDI .x28 .x28 48))) :
    Steps im s 3 3 (sel3 s) ∧
    (sel3 s).getReg .x28 = slot (s.getReg .x8) (s.getReg .x6) ∧
    (sel3 s).getReg .x6 = s.getReg .x6 ∧ (sel3 s).getReg .x8 = s.getReg .x8 :=
  ⟨.step h1 rfl (.step h2 rfl (.step h3 rfl (.refl _))), rfl, rfl, rfl⟩

def clip1 (s : MachineState) := execInstrBr s (.ORI .x28 .x6 40)
def clip2 (s : MachineState) (off : BitVec 13) :=
  execInstrBr (clip1 s) (.BEQ .x28 .x6 off)

/-- Branch to the clipped case on equality. All other layers fall through. -/
theorem clip_steps {im : Image} {s : MachineState} {off : BitVec 13} {i : Fin 4}
    (h1 : fetch im s = some (.base (.ORI .x28 .x6 40)))
    (h2 : fetch im (clip1 s) = some (.base (.BEQ .x28 .x6 off)))
    (h6 : s.getReg .x6 = scaled candidate i ∨ s.getReg .x6 = scaled fallback i) :
    Steps im s 2 2 (clip2 s off) ∧ (clip2 s off).pc =
      if i = 3 then (s.pc + 4) + signExtend13 off else (s.pc + 4) + 4 := by
  refine ⟨.step h1 rfl (.step h2 rfl (.refl _)), ?_⟩
  have flag : clip (s.getReg .x6) = decide (i = 3) := by
    rcases h6 with h|h <;> rw [h]
    · exact (clip_test i).1
    · exact (clip_test i).2
  change (if clip (s.getReg .x6) then (clip1 s).setPC ((s.pc+4) + signExtend13 off)
          else (clip1 s).setPC ((s.pc+4) + 4)).pc = _
  rw [flag]
  by_cases eq : i = 3 <;> simp [eq, MachineState.setPC]

#print axioms old_tests
#print axioms clip_test
#print axioms low_eq
#print axioms windows
#print axioms slot_test
#print axioms select_steps
#print axioms clip_steps
end Alias29.U2752.RankTests

-- rss41002
