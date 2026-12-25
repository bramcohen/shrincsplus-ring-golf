import PathUnpackCode

/-! Read either limb of a low field. A second LD is issued only when
the bits actually cross a word boundary. Bits above n remain unspecified. -/

namespace Alias29.U2752.PathUnpack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open PathMemory
set_option autoImplicit false
set_option maxRecDepth 6400
set_option maxHeartbeats 800000

variable {im : Image} {s t u : MachineState} {a b : Code} {p n j : Nat}

structure Run (im : Image) (s t : MachineState) (c : Code) : Prop where
  steps : Steps im s c.length c.length t
  pc : t.pc = s.pc + BitVec.ofNat 64 (4*c.length)
  regs : ∀ i, i ∉ [Reg.x28,.x29,.x30,.x31] → t.getReg i = s.getReg i

theorem Run.trans (x : Run im s t a) (y : Run im t u b) : Run im s u (a ++ b) := by
  refine ⟨?_, ?_, fun i h => (y.regs i h).trans (x.regs i h)⟩
  · rw [List.length_append]
    exact x.steps.trans y.steps
  · rw [y.pc,x.pc,List.length_append,Nat.mul_add,BitVec.ofNat_add,BitVec.add_assoc]

theorem first (h : CodeAt im s.pc (a ++ b)) : CodeAt im s.pc a := by
  simpa using CodeAt.sub h 0 a.length (by simp)

theorem Run.next (x : Run im s t a) (h : CodeAt im s.pc (a ++ b)) : CodeAt im t.pc b := by
  rw [x.pc]
  have sub := CodeAt.sub h a.length b.length (by simp)
  rwa [List.drop_left, List.take_length] at sub

private theorem ld (rd : Reg) (hj : j < 344) (base : s.getReg .x21 = 1024#64) :
    ordinaryStep s (.base (.LD rd .x21 (disp j))) =
      some (execInstrBr s (.LD rd .x21 (disp j))) := by
  apply if_pos
  change accessValid (s.getReg .x21 + signExtend12 (disp j)) 8 = true
  rw [base,(loads hj).2.2]
  exact (aligned hj).2.2.2

theorem read_piece (hc : CodeAt im s.pc (piece p n)) (inside : p+n ≤ 22016)
    (nz : 0 < n) (small : n ≤ 64) (base : s.getReg .x21 = 1024#64) :
    ∃ t, Run im s t (piece p n) ∧ t.mem = s.mem ∧ t.getReg .x31 = s.getReg .x31 ∧
      (t.getReg .x28).extractLsb' 0 n = read s p n := by
  let q := p/64
  let x := execInstrBr s (.LD .x28 .x21 (disp q))
  let y := execInstrBr x (.SRLI .x28 .x28 (BitVec.ofNat 6 (p%64)))
  have ok : q < 344 := by unfold q; omega
  have beginRun : Steps im s 2 2 y := by
    refine .step (c := 1) (t := x) ((hc.fetch s rfl).trans (loads ok).1) (ld _ ok base) ?_
    exact .step ((hc.tail.fetch x rfl).trans (shifts _).1) rfl (.refl _)
  have value : y.getReg .x28 = word s q >>> (p%64) := by
    change s.getMem (s.getReg .x21 + signExtend12 (disp q)) >>> (BitVec.ofNat 6 (p%64)).toNat = _
    rw [base,(loads ok).2.2,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show p%64 < 2^6 by omega)]
    rfl
  by_cases fits : p%64+n ≤ 64
  · rw [piece,if_pos fits]
    refine ⟨y,⟨beginRun,?_,?_⟩,rfl,rfl,?_⟩
    · change s.pc + 4#64 + 4#64 = s.pc + 8#64
      rw [BitVec.add_assoc]; rfl
    · intro i hi
      simp only [List.mem_cons,not_or] at hi
      simp only [x,y,execInstrBr,MachineState.getReg_setPC,
        MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hi.1)]
    · rw [value]; exact shifted_read _ fits
  · have ok' : q+1 < 344 := by
      have h := window inside
      unfold span at h
      rw [if_neg nz.ne'] at h
      unfold q
      omega
    let z := execInstrBr y (.LD .x29 .x21 (disp (q+1)))
    let w := execInstrBr z (.SLLI .x29 .x29 (BitVec.ofNat 6 (64-p%64)))
    let v := execInstrBr w (.OR .x28 .x28 .x29)
    rw [piece,if_neg fits] at hc ⊢
    have r := hc.tail.tail
    have last : Steps im y 3 3 v := by
      refine .step (c := 2) (t := z) ((r.fetch y rfl).trans (loads ok').2.1)
        (ld _ ok' (s := y) base) ?_
      refine .step (c := 1) (t := w) ((r.tail.fetch z rfl).trans (shifts _).2.1) rfl ?_
      exact .step (r.tail.tail.fetch w rfl) rfl (.refl _)
    refine ⟨v,⟨beginRun.trans last,?_,?_⟩,rfl,rfl,?_⟩
    · change s.pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 = s.pc + 20#64
      simp only [BitVec.add_assoc]; rfl
    · intro i hi
      simp only [List.mem_cons,not_or] at hi
      simp only [v,w,z,y,x,execInstrBr,MachineState.getReg_setPC,
        MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hi.1),
        MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hi.2.1)]
    · change (y.getReg .x28 ||| s.getMem (s.getReg .x21 + signExtend12 (disp (q+1))) <<<
        (BitVec.ofNat 6 (64-p%64)).toNat).extractLsb' 0 n = _
      rw [value,base,(loads ok').2.2,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show 64-p%64 < 2^6 by omega)]
      exact joined_read _ _ small

#print axioms read_piece
end Alias29.U2752.PathUnpack
