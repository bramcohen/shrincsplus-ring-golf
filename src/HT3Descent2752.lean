import HT3FrameRead2752
import TopSeekDispatch

/-! From the start of frame installation to the first tip, without
assuming any heap fields, list capacities, or register values. -/
namespace Alias29.U2752.HT3.Frames
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

variable {im : Image} {startPC b : Word} {s t u v : MachineState} {j : Nat}

/-- The nine nonroot frames on the left spine. Each starts with room
for a first entry. The last one has no left child. -/
private def Ready (i : Nat) :=
  1 ≤ i ∧ i < 824 ∧ Span (addr i) 64 ∧ addr i ≠ 0x92040 ∧
    (((lists i).truncate 32).zeroExtend 64).ult
      (((limit i (lists i)).truncate 32).zeroExtend 64) = true ∧
    ((if i < 412 then addr (2*i) else 0).truncate 32).zeroExtend 64 =
      (if i = 512 then 0 else addr (2*i)) ∧
    addr (2*i) ≠ 0

private theorem ready : ∀ d : Fin 9, Ready (2 ^ (d.val + 1)) := by
  unfold Ready Span
  decide +kernel

private structure AtNode (b : Word) (i : Nat) (t u : MachineState) : Prop where
  pc : u.pc = b
  ptr : u.getReg .x4 = addr i
  keep : Kept t u

private theorem readField (k : Kept t u) (p : u.getReg .x4 = addr j)
    (al : Span (addr j) 64) (off : Nat) :
    TopSeek.field u off = (t.getWord32 (addr j + BitVec.ofNat 64 off)).zeroExtend 64 := by
  rw [TopSeek.field, p, word_eq_getWord32 al.1, MachineState.getWord32,
    MachineState.getWord32, MachineState.getMem, MachineState.getMem, k.mem]

private theorem visit (c : CodeAt im b TopSeek.code) (e : Exit startPC s t)
    (atN : AtNode b j t u) (ok : Ready j) :
    ∃ a, Steps im u 6 6 a ∧ a.pc = loc b (if j = 512 then 65 else 6) ∧
      a.getReg .x4 = addr j ∧ Kept t a := by
  obtain ⟨lo, hi, span, ne, room, child, pos⟩ := ok
  have h := e.heap.readback j lo hi
  have rd := readField atN.keep atN.ptr span
  have nr : root u = false := by
    rw [root, atN.ptr, atN.keep.regs _ (by decide), e.start]
    exact beq_eq_false_iff_ne.mpr ne
  have nf : full u = false := by
    rw [full, rd, rd]
    change (!((t.getWord32 (addr j + 4)).zeroExtend 64).ult
      ((t.getWord32 (addr j + 8)).zeroExtend 64)) = false
    rw [h.finish, h.limit, room]
    rfl
  have lf : TopSeek.field u 16 = if j = 512 then 0 else addr (2*j) := by
    rw [rd]
    change (t.getWord32 (addr j + 16)).zeroExtend 64 = _
    rw [h.left, child]
  have dest : seekPC u = if j = 512 then 65 else 6 := by
    by_cases last : j = 512 <;> simp [seekPC, nr, nf, TopSeek.tip, lf, last]
    exact pos
  obtain ⟨a, run, here, ptr, keep⟩ := TopSeek.seek c atN.pc (atN.ptr.symm ▸ span)
  rw [dest] at here
  simp only [seekCost, nr, nf, Bool.false_eq_true, if_false] at run
  exact ⟨a, run, here, ptr.trans atN.ptr, atN.keep.trans keep⟩

private theorem descend (c : CodeAt im b TopSeek.code) (e : Exit startPC s t)
    (atN : AtNode b j t u) (ok : Ready j) (inner : j ≠ 512) :
    ∃ v, Steps im u 18 18 v ∧ AtNode b (2*j) t v := by
  obtain ⟨a, run, here, ptr, keep⟩ := visit c e atN ok
  rw [if_neg inner] at here
  obtain ⟨lo, hi, span, _, _, child, _⟩ := ok
  have h := e.heap.readback j lo hi
  have rd := readField keep ptr span
  obtain ⟨v, next, pc, out⟩ := TopSeek.join c here (ptr.symm ▸ span)
  have left : TopSeek.field a 16 = addr (2*j) := by
    rw [rd]
    change (t.getWord32 (addr j + 16)).zeroExtend 64 = _
    rw [h.left, child, if_neg inner]
  have zero : TopSeek.field a 24 = 0 := by
    rw [rd]; exact congrArg (BitVec.zeroExtend 64) h.step
  have empty : TopSeek.field a 28 = 0 := by
    rw [rd]; exact congrArg (BitVec.zeroExtend 64) h.cur
  have inactive : live a = false := by rw [live, empty]; rfl
  have lazy : TopSeek.batch a = false := by
    rw [TopSeek.batch, keep.regs _ (by decide), e.batch]; rfl
  have pos := out.frame
  simp only [joinCost, joinPC, inactive, lazy, Bool.false_eq_true, Bool.false_or, if_false]
    at next pc pos
  rw [draw, left, zero, show offset 0 = 0#64 by rfl, BitVec.add_zero] at pos
  rw [loc, Nat.mul_zero, BitVec.add_zero] at pc
  exact ⟨_, run.trans next, pc, pos, keep.trans out.toKept⟩

private theorem spine (c : CodeAt im b TopSeek.code) (e : Exit startPC s t)
    (eq : b = startPC + 512) (d : Nat) (bound : d ≤ 8) :
    ∃ u, Steps im t (13 + 18*d) (13 + 18*d) u ∧ AtNode b (2^(d+1)) t u := by
  induction d with
  | zero =>
    have h := e.heap.readback 1 le_rfl (by decide)
    obtain ⟨a, run, pc, ptr, keep⟩ := initial_root c (e.pc.trans eq.symm)
      e.root e.start e.batch h.left h.step h.cur
    exact ⟨_, run, pc, ptr, keep⟩
  | succ d ih =>
    obtain ⟨a, run, node⟩ := ih (by omega)
    have ne : 2^(d+1) ≠ 512 := by
      have all : ∀ k : Fin 8, 2^(k.val+1) ≠ (512 : Nat) := by decide
      exact all ⟨d, by omega⟩
    obtain ⟨v, step, finish⟩ := descend c e node (ready ⟨d, by omega⟩) ne
    rw [Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_succ, ← Nat.add_assoc]
    exact ⟨v, run.trans step, finish⟩

/-- The freshly installed heap reaches index 512 in 157 cycles.
Six more test capacity and dispatch to the tip code. -/
theorem firstTip (c : CodeAt im b TopSeek.code) (e : Exit startPC s t)
    (eq : b = startPC + 512) :
    ∃ v, Steps im t 163 163 v ∧ v.pc = loc b 65 ∧ v.getReg .x4 = addr 512 ∧ Kept t v := by
  obtain ⟨u, run, atN⟩ := spine c e eq 8 le_rfl
  obtain ⟨v, step, here, ptr, keep⟩ := visit c e atN (ready ⟨8, by decide⟩)
  exact ⟨v, run.trans step, here, ptr, keep⟩

/-- All 823 frames are still readable. In particular the frame at x4
has the initial list pointer, nonce and leaf triple for the first tip. -/
structure First (pc : Word) (s v : MachineState) : Prop where
  here : v.pc = pc
  frame : v.getReg .x4 = addr 512
  start : v.getReg .x6 = 0x92040
  batch : v.getReg .x7 = 0
  saved : v.getReg .x26 = 0
  radix : v.getReg .x27 = 131
  last : v.getReg .x28 = 0x9edc0
  kept : RegsPreserved (clobber ++ TopSeek.scratch) s v
  heap : Heap 823 s v

private theorem install_seek (c : CodeAt im b TopSeek.code) (eq : b = startPC + 512)
    (init : ∃ t k z, Steps im s k z t ∧ k ≤ z ∧ z ≤ 60915 ∧ Exit startPC s t) :
    ∃ v k z, Steps im s k z v ∧ k ≤ z ∧ z ≤ 61078 ∧ First (loc b 65) s v := by
  obtain ⟨t, k, z, setup, kz, cost, e⟩ := init
  obtain ⟨v, run, pc, ptr, keep⟩ := firstTip c e eq
  refine ⟨v, _, _, setup.trans run, by omega, by omega, pc, ptr,
    (keep.regs _ (by decide)).trans e.start, (keep.regs _ (by decide)).trans e.batch,
    (keep.regs _ (by decide)).trans e.saved, (keep.regs _ (by decide)).trans e.radix,
    (keep.regs _ (by decide)).trans e.last,
    e.kept.trans keep.regs (fun _ hr => List.mem_append_left _ hr)
      (fun _ hr => List.mem_append_right _ hr), ?_, ?_⟩
  · intro a outside
    rw [MachineState.getMem, keep.mem]
    exact e.heap.outside a outside
  · intro i lo hi off bound
    rw [MachineState.getMem, keep.mem]
    exact e.heap.fieldAt i lo hi off bound

theorem keygen_firstTip (hp : s.pc = 0x117c) :
    ∃ v k z, Steps Keygen.Image2752.image s k z v ∧ k ≤ z ∧ z ≤ 61078 ∧
      First 0x1480 s v :=
  install_seek TopSeek.keygen rfl (keygen hp)

theorem signer_firstTip (hp : s.pc = 0x583c) :
    ∃ v k z, Steps Signer.image s k z v ∧ k ≤ z ∧ z ≤ 61078 ∧ First 0x5b40 s v :=
  install_seek TopSeek.signer rfl (signer hp)

#print axioms firstTip
#print axioms keygen_firstTip
#print axioms signer_firstTip

end Alias29.U2752.HT3.Frames
