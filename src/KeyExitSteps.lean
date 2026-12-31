import KeyExitWords

/-! A local verifier suffix under a CodeAt hypothesis. XOR each limb
with its counterpart, OR the differences, and use SLTU to make the
HALT status exactly zero or one. Both cases have the same instruction
count. The final ECALL is fetched here and charged separately. -/

namespace Alias29.U2752.KeyExit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv

/-- Enter with computed limbs in x6 and x7. -/
def core : List (BitVec 32) :=
  [0x02003503, 0x00a34333, 0x02803503, 0x00a3c3b3,
   0x00736533, 0x00a03533, 0x00100293, 0x00000073]

/-- Load the computed limbs from 0(x12) and 8(x12) first. -/
def code : List (BitVec 32) := 0x00063303 :: 0x00863383 :: core

structure Done (im : Image) (s u : MachineState) (k : ℕ)
    (computed supplied : PublicKey) : Prop where
  steps : Steps im s k k u
  pc : u.pc = s.pc + BitVec.ofNat 64 (4*k)
  halt : fetch im u = some (.base .ECALL)
  mode : u.getReg .x5 = 1#64
  status : u.getReg .x10 = if computed = supplied then 0 else 1
  mem : ∀ p, u.getMem p = s.getMem p
  regs : ∀ i, i ≠ .x5 → i ≠ .x6 → i ≠ .x7 → i ≠ .x10 → u.getReg i = s.getReg i

variable {im : Image} {s : MachineState} {computed supplied : PublicKey}

private theorem readStep (s : MachineState) (a : BitVec 12)
    (ok : accessValid (0#64 + signExtend12 a) 8 = true) :
    ordinaryStep s (.base (.LD .x10 .x0 a)) = some (execInstrBr s (.LD .x10 .x0 a)) := by
  have valid : memoryArgumentsValid s (.LD .x10 .x0 a) = true := ok
  simp only [ordinaryStep, valid, if_true]

theorem compare (here : CodeAt im s.pc core) (key : Stored s supplied)
    (low : s.getReg .x6 = lo computed) (high : s.getReg .x7 = hi computed) :
    ∃ u, Done im s u 7 computed supplied := by
  unfold core at here
  let a := execInstrBr s (.LD .x10 .x0 32)
  let b := execInstrBr a (.XOR .x6 .x6 .x10)
  let c := execInstrBr b (.LD .x10 .x0 40)
  let d := execInstrBr c (.XOR .x7 .x7 .x10)
  let e := execInstrBr d (.OR .x10 .x6 .x7)
  let f := execInstrBr e (.SLTU .x10 .x0 .x10)
  let u := execInstrBr f (.ADDI .x5 .x0 1)
  have fa : fetch im s = some (.base (.LD .x10 .x0 32)) := by
    exact (here.fetch s rfl).trans rfl
  have fb : fetch im a = some (.base (.XOR .x6 .x6 .x10)) := by
    exact (here.tail.fetch a rfl).trans rfl
  have fc : fetch im b = some (.base (.LD .x10 .x0 40)) := by
    exact (here.tail.tail.fetch b rfl).trans rfl
  have fd : fetch im c = some (.base (.XOR .x7 .x7 .x10)) := by
    exact (here.tail.tail.tail.fetch c rfl).trans rfl
  have fe : fetch im d = some (.base (.OR .x10 .x6 .x7)) := by
    exact (here.tail.tail.tail.tail.fetch d rfl).trans rfl
  have ff : fetch im e = some (.base (.SLTU .x10 .x0 .x10)) := by
    exact (here.tail.tail.tail.tail.tail.fetch e rfl).trans rfl
  have fu : fetch im f = some (.base (.ADDI .x5 .x0 1)) := by
    exact (here.tail.tail.tail.tail.tail.tail.fetch f rfl).trans rfl
  have halt : fetch im u = some (.base .ECALL) := by
    exact (here.tail.tail.tail.tail.tail.tail.tail.fetch u rfl).trans rfl
  have path : Steps im s 7 7 u :=
    .step fa (readStep s 32 (by decide))
      (.step fb (show ordinaryStep a _ = some b from rfl)
      (.step fc (readStep b 40 (by decide))
      (.step fd (show ordinaryStep c _ = some d from rfl)
      (.step fe (show ordinaryStep d _ = some e from rfl)
      (.step ff (show ordinaryStep e _ = some f from rfl)
      (.step fu (show ordinaryStep f _ = some u from rfl) (.refl _)))))))
  refine ⟨u, path, ?_, halt, rfl, ?_, fun _ => rfl, ?_⟩
  · change s.pc + 4 + 4 + 4 + 4 + 4 + 4 + 4 = _
    simp only [BitVec.add_assoc]
    rfl
  · change (if (0 : Word).ult (diff (s.getReg .x6) (s.getReg .x7)
      (s.getMem 32) (s.getMem 40)) then (1 : Word) else 0) = _
    rw [low, high, key.low, key.high]
    exact status _ _
  · intro i i5 i6 i7 i10
    simp only [u, f, e, d, c, b, a, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm i5), MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm i6),
      MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm i7), MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm i10)]

theorem run (here : CodeAt im s.pc code) (key : Stored s supplied) (buf : Packed s computed) :
    ∃ u, Done im s u 9 computed supplied := by
  unfold code at here
  let a := execInstrBr s (.LD .x6 .x12 0)
  let b := execInstrBr a (.LD .x7 .x12 8)
  have first : fetch im s = some (.base (.LD .x6 .x12 0)) := by
    exact (here.fetch s rfl).trans rfl
  have second : fetch im a = some (.base (.LD .x7 .x12 8)) := by
    exact (here.tail.fetch a rfl).trans rfl
  have path : Steps im s 2 2 b := by
    refine .step first ?_ (.step second ?_ (.refl _))
    · have h : memoryArgumentsValid s (.LD .x6 .x12 0) = true := by
        change accessValid (s.getReg .x12 + 0#64) 8 = true
        rw [BitVec.add_zero]
        exact buf.first
      simp only [ordinaryStep, h, if_true]
      rfl
    · have h : memoryArgumentsValid a (.LD .x7 .x12 8) = true := buf.second
      simp only [ordinaryStep, h, if_true]
      rfl
  have low : b.getReg .x6 = lo computed := by
    change s.getMem (s.getReg .x12 + 0#64) = _
    rw [BitVec.add_zero]
    exact buf.low
  obtain ⟨u, done⟩ := compare (s := b) here.tail.tail (key.keep (t := b) rfl rfl) low buf.high
  refine ⟨u, path.trans done.steps, ?_, done.halt, done.mode, done.status, done.mem, ?_⟩
  · rw [done.pc]
    change s.pc + 4 + 4 + 28 = _
    rw [BitVec.add_assoc, BitVec.add_assoc]
    rfl
  · intro i i5 i6 i7 i10
    rw [done.regs i i5 i6 i7 i10]
    simp only [b, a, execInstrBr, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm i6), MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm i7)]

#print axioms compare
#print axioms run
end Alias29.U2752.KeyExit

-- rss41002
