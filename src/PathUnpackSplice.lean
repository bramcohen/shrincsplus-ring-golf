import PathUnpackSplit

/-! Rebuild a sibling for either side of the merge. The load from the
record is for the previously unpacked high digit, not the low strip. -/

namespace Alias29.U2752.PathUnpack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open PathMemory
set_option autoImplicit false
set_option maxRecDepth 6400
set_option maxHeartbeats 800000

variable {s : MachineState} {z : Bytes 2752} {a k p n : Nat} {im : Image}

structure Parts (t : MachineState) (x : BitVec 129) : Prop where
  low : t.getReg .x31 = x.extractLsb' 0 64
  mid : t.getReg .x28 = x.extractLsb' 64 64
  bit : t.getReg .x30 = BitVec.ofNat 64 (PathMerge.high x)

theorem combine (hc : CodeAt im s.pc (splice k n)) (area : Area a) (hk : k < 36)
    (base : s.getReg .x18 = BitVec.ofNat 64 a) (haveWords : Loaded s z p n)
    (wide : 64 < n) (narrow : n < 128) :
    ∃ t, Run im s t (splice k n) ∧ t.mem = s.mem ∧
      Parts t (node z p n (s.getMem (cell a k 32))) := by
  let d := BitVec.ofNat 6 (128-n)
  let e := BitVec.ofNat 6 (n-64)
  let x := execInstrBr s (.SLLI .x28 .x28 d)
  let y := execInstrBr x (.SRLI .x28 .x28 d)
  let v := execInstrBr y (.LD .x29 .x18 (slot k 32))
  let w := execInstrBr v (.SRLI .x30 .x29 d)
  let r := execInstrBr w (.SLLI .x29 .x29 e)
  let b := execInstrBr r (.OR .x28 .x28 .x29)
  let t := execInstrBr b (.ANDI .x30 .x30 1)
  have addr := ptr base hk 32 le_rfl
  have ok : memoryArgumentsValid y (.LD .x29 .x18 (slot k 32)) = true := by
    change accessValid (s.getReg .x18 + signExtend12 (slot k 32)) 8 = true
    rw [addr]
    exact area.valid hk le_rfl (by decide)
  have run : Steps im s 7 7 t := by
    unfold splice at hc
    refine .step (c := 6) (t := x) ((hc.fetch s rfl).trans (shifts _).2.2.1) rfl ?_
    refine .step (c := 5) (t := y) ((hc.tail.fetch x rfl).trans (shifts _).1) rfl ?_
    refine .step (c := 4) (t := v) ((hc.tail.tail.fetch y rfl).trans (row hk).1) (if_pos ok) ?_
    have rest := hc.tail.tail.tail
    refine .step (c := 3) (t := w) ((rest.fetch v rfl).trans (shifts _).2.2.2) rfl ?_
    refine .step (c := 2) (t := r) ((rest.tail.fetch w rfl).trans (shifts _).2.1) rfl ?_
    refine .step (c := 1) (t := b) (rest.tail.tail.fetch r rfl) rfl ?_
    exact .step (rest.tail.tail.tail.fetch b rfl) rfl (.refl _)
  have dn : d.toNat = 128-n := Nat.mod_eq_of_lt (show 128-n < 2^6 by omega)
  have en : e.toNat = n-64 := Nat.mod_eq_of_lt (show n-64 < 2^6 by omega)
  refine ⟨t,⟨run,?_,?_⟩,rfl,lower _ wide haveWords.lo,?_,?_⟩
  · change s.pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 = s.pc + 28#64
    simp only [BitVec.add_assoc]; rfl
  · intro i hi
    simp only [List.mem_cons,not_or] at hi
    simp only [x,y,v,w,r,b,t,execInstrBr,MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hi.1),
      MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hi.2.1),
      MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hi.2.2.1)]
  · change ((s.getReg .x28 <<< d.toNat) >>> d.toNat) |||
      (s.getMem (s.getReg .x18 + signExtend12 (slot k 32)) <<< e.toNat) = _
    rw [dn,en,addr]
    exact upper _ wide narrow haveWords.hi
  · change (s.getMem (s.getReg .x18 + signExtend12 (slot k 32)) >>> d.toNat) &&& 1#64 = _
    rw [dn,addr]
    exact top _ _ _ narrow

#print axioms combine
end Alias29.U2752.PathUnpack
