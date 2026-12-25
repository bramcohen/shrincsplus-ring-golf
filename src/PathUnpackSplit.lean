import PathUnpackRead
import PathUnpackBits

/-! Splice the supplied digit into the two loaded words and put the
129th bit on its own. Widths from 65 to 127 avoid shift-by-64 cases.
The five-word record layout works for arbitrary aligned placement
after the end of the HASH buffer. -/

namespace Alias29.U2752.PathUnpack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open PathMemory
set_option autoImplicit false
set_option maxRecDepth 6400
set_option maxHeartbeats 800000

variable {im : Image} {s t u : MachineState} {k p n a : Nat} {z : Bytes 2752}

structure Area (a : Nat) : Prop where
  start : 4192 ≤ a
  aligned : a%8 = 0
  room : a+1440 ≤ MEMORY_BYTES

def cell (a k o : Nat) := BitVec.ofNat 64 (a + 40*k + o)

theorem Area.val (h : Area a) (hk : k < 36) {o : Nat} (ho : o ≤ 32) :
    (cell a k o).toNat = a + 40*k + o := by
  have := h.room
  unfold MEMORY_BYTES at this
  rw [cell,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem Area.valid (h : Area a) (hk : k < 36) {o : Nat} (ho : o ≤ 32) (al : o%8 = 0) :
    accessValid (cell a k o) 8 = true := by
  have := h.room
  have := h.aligned
  apply accessValid_of_nat
  all_goals rw [h.val hk ho]; omega

theorem ptr (base : s.getReg .x18 = BitVec.ofNat 64 a) (hk : k < 36)
    (o : Nat) (ho : o ≤ 32) :
    s.getReg .x18 + signExtend12 (slot k o) = cell a k o := by
  have ext : ∀ i : Fin 1440, signExtend12 (BitVec.ofNat 12 i.val) = BitVec.ofNat 64 i.val :=
    by decide +kernel
  rw [base,slot,ext ⟨40*k+o,by omega⟩,cell,Nat.add_assoc,← BitVec.ofNat_add]

private theorem move (h : CodeAt im s.pc [0x000e0f93]) :
    ∃ t, Run im s t [0x000e0f93] ∧ t.mem = s.mem ∧ t.getReg .x31 = s.getReg .x28 := by
  let t := execInstrBr s (.ADDI .x31 .x28 0)
  refine ⟨t,⟨.step (h.fetch s rfl) rfl (.refl _),rfl,?_⟩,rfl,?_⟩
  · intro i hi
    simp only [t,execInstrBr,MachineState.getReg_setPC]
    apply MachineState.getReg_setReg_ne
    intro eq; apply hi; simp [← eq]
  · exact BitVec.add_zero _

structure Loaded (s : MachineState) (z : Bytes 2752) (p n : Nat) : Prop where
  lo : (s.getReg .x31).extractLsb' 0 64 = z.extractLsb' p 64
  hi : (s.getReg .x28).extractLsb' 0 (n-64) = z.extractLsb' (p+64) (n-64)

private theorem same {s t : MachineState} (h : t.mem = s.mem) (z : Bytes 2752)
    (input : readBuffer s 80 2752 = z) : readBuffer t 80 2752 = z := by
  cases s
  cases t
  cases h
  exact input

theorem both {b : Code} (hc : CodeAt im s.pc
    (piece p 64 ++ ([0x000e0f93] ++ (piece (p+64) (n-64) ++ b))))
    (inside : p+n ≤ 22016) (wide : 64 < n) (narrow : n < 128)
    (input : readBuffer s 80 2752 = z) (base : s.getReg .x21 = 1024#64) :
    ∃ t, (∀ u, Run im t u b → Run im s u
      (piece p 64 ++ ([0x000e0f93] ++ (piece (p+64) (n-64) ++ b)))) ∧
      CodeAt im t.pc b ∧ t.mem = s.mem ∧ t.getReg .x18 = s.getReg .x18 ∧ Loaded t z p n := by
  obtain ⟨v,pre,r,_,lo⟩ := read_piece (first hc) (by omega) (by decide) le_rfl base
  obtain ⟨w,mv,q,save⟩ := move (first (pre.next hc))
  have rest := mv.next (pre.next hc)
  have ptr := (mv.regs .x21 (by decide)).trans ((pre.regs .x21 (by decide)).trans base)
  obtain ⟨t,post,f,kept,hi⟩ := read_piece (first rest) (by omega) (by omega) (by omega) ptr
  exact ⟨t,fun _ u => pre.trans (mv.trans (post.trans u)),post.next rest,
    f.trans (q.trans r),(post.regs .x18 (by decide)).trans
      ((mv.regs .x18 (by decide)).trans (pre.regs .x18 (by decide))),
    ⟨by rw [kept,save,lo,read_eq input (by omega)],hi.trans (read_eq (same (q.trans r) z input)
      (by omega))⟩⟩

#print axioms both
end Alias29.U2752.PathUnpack
