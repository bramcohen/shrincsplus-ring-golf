import RingExitPaths
import Alias29Reloc

/-! §3.7. A relocatable reference frame for the signing ring.
The slot assignment below is a choice for this example. The public
image tables do not specify which registers occupy the 14 slots. -/

namespace Alias29.Images.Ring.Exit.Lookup
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv AttemptFrame
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

abbrev Words := List (BitVec 32)

variable {im : Image} {pc : Word} {s v a u : MachineState}

/-- Check a sequence of stores or loads against raw instruction words.
The order is arbitrary and can differ between entry and exit. -/
theorem sequence {op : Slot → Instruction} {words : Words} {ids : List Slot}
    (code : CodeAt im pc words)
    (ok : words.map decodeInstruction = ids.map (fun i => some (op i))) :
    Code im op (pc + BitVec.ofNat 64 (4 * ids.length)) ids pc := by
  induction ids generalizing pc words with
  | nil => simp [Code]
  | cons i ids ih =>
    cases words with
    | nil => simp at ok
    | cons w ws =>
      simp only [List.map_cons, List.cons.injEq] at ok
      refine ⟨fun t here => (code.fetch t here).trans ok.1, ?_⟩
      have tail := ih code.tail ok.2
      rw [BitVec.add_assoc, ← show BitVec.ofNat 64 4 = (4 : Word) from rfl,
        ← BitVec.ofNat_add, Nat.add_comm 4, ← Nat.mul_succ] at tail
      exact tail

def layout (i : Slot) : Reg :=
  (#v[Reg.x1,.x8,.x9,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27,.x28]).get i

def order : List Slot := List.finRange 14

def saveWords : Words :=
  [0xf9010113, -- allocate 112 bytes
   0x00113023, 0x00813423, 0x00913823, 0x01213c23, 0x03313023, 0x03413423, 0x03513823,
   0x03613c23, 0x05713023, 0x05813423, 0x05913823, 0x05a13c23, 0x07b13023, 0x07c13423]

def restoreWords : Words :=
  [0x00013083, 0x00813403, 0x01013483, 0x01813903, 0x02013983, 0x02813a03, 0x03013a83,
   0x03813b03, 0x04013b83, 0x04813c03, 0x05013c83, 0x05813d03, 0x06013d83, 0x06813e03,
   0x07010113, 0x00008067] -- deallocate and return

structure Pushed (im : Image) (v a : MachineState) : Prop where
  steps : Steps im v 15 15 a
  pc : a.pc = v.pc + 60
  ptr : a.getReg .x2 = base sp
  keep : ∀ r, r ≠ .x2 → a.getReg r = v.getReg r
  saved : ∀ i, a.getMem (addr sp i) = v.getReg (layout i)
  frame : ∀ z : Word, z.toNat < (base sp).toNat ∨ sp.toNat ≤ z.toNat → a.getMem z = v.getMem z

theorem push (code : CodeAt im v.pc saveWords) (ptr : v.getReg .x2 = sp) :
    ∃ a, Pushed im v a := by
  let t := (v.setReg .x2 (base sp)).setPC (v.pc+4)
  have op : fetch im v = some (.base (.ADDI .x2 .x2 3984)) :=
    (CodeAt.fetch code v rfl).trans rfl
  have alloc : ordinaryStep v (.base (.ADDI .x2 .x2 3984)) = some t := by
    change some ((v.setReg .x2 (v.getReg .x2 + signExtend12 3984)).setPC (v.pc+4)) = _
    rw [ptr]
    rfl
  have writes : Code im (stores layout) (t.pc + 56) order t.pc :=
    sequence (ids := order) (op := stores layout) (CodeAt.tail code) rfl
  obtain ⟨a, run, pos, keep, saved, outside⟩ := spill room order (s := t) rfl writes
  refine ⟨a, .step op alloc run, ?_, keep .x2, fun r ne => (keep r).trans ?_, ?_, ?_⟩
  · rw [pos, show t.pc = v.pc + 4 from rfl, BitVec.add_assoc]
    rfl
  · exact MachineState.getReg_setReg_ne _ _ _ _ ne.symm
  · intro i
    refine (saved i (by simp [order])).trans ?_
    exact MachineState.getReg_setReg_ne v _ _ (base sp)
      ((show ∀ i, Reg.x2 ≠ layout i by decide) i)
  · intro z hz
    apply outside
    rintro i _ rfl
    have bounds := (slot_address room i).2
    omega

/-- All the live registers, including the return address, are covered
by actual LDs. Nothing about their values at reload is required. -/
theorem Pushed.reload (p : Pushed im v a) (ptr : u.getReg .x2 = base sp)
    (code : CodeAt im u.pc restoreWords) : Reload im v a u layout order (u.pc + 56) := by
  have reads : Code im (loads layout) (u.pc + 56) order u.pc := by
    have first := CodeAt.sub code 0 14 (by decide)
    rw [show u.pc + BitVec.ofNat 64 (4 * 0) = u.pc from BitVec.add_zero _] at first
    exact sequence (ids := order) (op := loads layout) first rfl
  refine ⟨ptr, reads, by decide, by decide, fun i _ => p.saved i, ?_, ?_, ?_⟩
  · intro r hr missing
    exact (missing ((show ∀ q ∈ Reg.x1 :: regs, q ∈ order.map layout by decide) r hr)).elim
  · intro z pos
    exact (CodeAt.fetch_at code 14 0x07010113 rfl z pos).trans rfl
  · intro z pos
    rw [BitVec.add_assoc] at pos
    exact (CodeAt.fetch_at code 15 0x00008067 rfl z pos).trans rfl

#print axioms sequence
#print axioms push
#print axioms Pushed.reload
end Alias29.Images.Ring.Exit.Lookup
