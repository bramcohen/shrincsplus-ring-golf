import TopTwinsSave

/-! Readback at the exit of the HT3 insertion loop. -/
namespace Alias29.U2752.TopTwins
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 1200000

variable {s t u : MachineState} {im : Image} {base : Word} {n : Nat}

structure Layout (s : MachineState) (n : Nat) : Prop extends Ready s n where
  frameAligned : (s.getReg .x4).toNat % 8 = 0
  before : (s.getReg .x4).toNat + 8 ≤ (s.getReg .x16).toNat

theorem Layout.frame (h : Layout s n) : Frame s := by
  have lo := h.before
  have hi := h.bound
  exact ⟨h.frameAligned, by omega⟩

theorem Layout.slot_bound (h : Layout s n) {i : Nat} (hi : i < n) :
    (slot s i).toNat = (s.getReg .x16).toNat + 32*i := by
  have e := h.entries
  have r := h.room
  have small : MEMORY_BYTES < 2^64 := by decide
  have idx : (BitVec.ofNat 64 (32*i)).toNat = 32*i := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [slot, BitVec.toNat_add_of_lt (by omega), idx]

theorem Layout.unchanged (h : Layout s n) (out : Outcome s u n) :
    u.getMem (s.getReg .x4) = s.getMem (s.getReg .x4) := by
  rcases out with ⟨_,_,mem⟩ | ⟨i,hi,_,_,_,mem⟩
  · exact mem _
  have lo := h.before
  have e := h.entries
  have r := h.room
  have small : MEMORY_BYTES < 2^64 := by decide
  have old := h.slot_bound hi
  have d : (24 : Word).toNat = 24 := rfl
  have sep (p : Word) (lower : (s.getReg .x16).toNat ≤ p.toNat)
      (up : p.toNat ≤ (s.getReg .x8).toNat) : s.getReg .x4 ≠ p + 24 := by
    intro he
    have he' := congrArg BitVec.toNat he
    rw [BitVec.toNat_add_of_lt (by omega)] at he'
    omega
  rw [mem, if_neg (sep _ (by omega) le_rfl), if_neg (sep _ (by omega) (by omega))]

structure Exit (s t : MachineState) (n : Nat) (base : Word) : Prop where
  pc : t.pc = target base (s.getReg .x7)
  regs : RegsPreserved [.x16,.x19,.x26] s t
  cursor : t.getReg .x16 = if s.getReg .x7 = 0 then s.getReg .x8 + 32 else s.getReg .x7 - 1
  start : extractWord32 (t.getMem (s.getReg .x4)) 0 = extractWord32 (s.getMem (s.getReg .x4)) 0
  newEnd : (extractWord32 (t.getMem (s.getReg .x4)) 1).toNat = (s.getReg .x8).toNat + 32
  scan : ∃ u, Outcome s u n ∧ t.getReg .x26 = u.getReg .x26 ∧
    ∀ p, p ≠ s.getReg .x4 → t.getMem p = u.getMem p

theorem Layout.run (h : Layout s n) (block : CodeAt im base code) (pc : s.pc = base) :
    ∃ t k, Steps im s k k t ∧ k ≤ 7*n+8 ∧ Exit s t n base := by
  obtain ⟨u,t,k,steps,_,bound,pc',regs,kept,out,saved⟩ := h.frame.steps h.toReady block pc
  have word : t.getMem (s.getReg .x4) = endWord s := by
    rw [saved.mem, kept .x4 (by decide), if_pos rfl, endWord, endWord,
      kept .x4 (by decide), kept .x8 (by decide), h.unchanged out]
  refine ⟨_,_,steps,bound,pc',regs,?_,?_,?_,u,out,saved.regs _ (by decide),?_⟩
  · rw [saved.cursor, kept .x7 (by decide), kept .x8 (by decide)]
  · rw [word, endWord]
    exact (WordMem.extractWord32_replaceWord32_other _ _).2
  · have lim : MEMORY_BYTES < 2^32 := by decide
    have room := h.room
    have d : (32 : Word).toNat = 32 := rfl
    rw [word, endWord, (WordMem.extractWord32_replaceWord32_same _ _).2,
      BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    rfl
  · intro p ne
    rw [saved.mem, kept .x4 (by decide), if_neg ne]

end Alias29.U2752.TopTwins
