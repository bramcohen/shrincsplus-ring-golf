import SignHT0Screen

/-! Actual HT1, HT2 and HT3 instructions, including HT3's first-digit
correction. The three offer callbacks end with the same three returns. -/
namespace Alias29.U2752.Signer.UpperScreen
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT0Screen
set_option autoImplicit false
set_option maxRecDepth 11000
set_option maxHeartbeats 1500000

inductive Layer | one | two | three deriving DecidableEq, Repr

def entryPC : Layer → Word | .one => 0x27f8 | .two => 0x2dc0 | .three => 0x3324
def countPC : Layer → Word | .one => 0x280c | .two => 0x2dd4 | .three => 0x3338
def checkPC : Layer → Word | .one => 0x2824 | .two => 0x2dec | .three => 0x335c
def resetPC : Layer → Word | .one => 0x282c | .two => 0x2df4 | .three => 0x3364
def rowsPC : Layer → Word | .one => 0x2830 | .two => 0x2df8 | .three => 0x3368
def maskPC : Layer → Word | .one => 0x2be4 | .two => 0x3140 | .three => 0x371c
def refusePC : Layer → Word | .one => 0x2bf4 | .two => 0x3150 | .three => 0x372c
def noPC : Layer → Word | .one => 0x2770 | .two => 0x2d38 | .three => 0x3294

def extra (l : Layer) := if l = .two then 0 else 1
def size (l : Layer) := 21 + extra l
def top (l : Layer) := if l = .two then 53 else 42
def full (l : Layer) : Word := if l = .two then 511 else 1023
def turnCost (l : Layer) := if l = .three then 9 else 6

def longRows : List Row :=
  [[0,1,2,3,4,5,6], [2,3,4,5,6,0,1], [4,5,6,0,1,2,3], [5,6,0,1,2,3,4],
   [7,8,1,2,3,4,5,6,0], [8,7,3,4,5,6,0,1,2], [9,7,8,0,1,2,3,4,5,6],
   [9,8,7,3,4,5,6,0,1,2], [9,7,8,6,0,1,2,3,4,5]]

def table (l : Layer) := if l = .two then rows else longRows

def setupCode (l : Layer) : List (BitVec 32) :=
  [0x000f8093,0x000426b7,0x00000713,
   if l = .two then 0x03500793 else 0x02a00793,
   if l = .two then 0x01500813 else 0x01600813]
def loopCode (l : Layer) : List (BitVec 32) :=
  if l = .three then
    [0x0006b303,0xfea80393,0x0013b393,0x00730333,0x00f33333,
     0x00670733,0x00868693,0xfff80813,0xfe0810e3]
  else [0x0006b303,0x00f33333,0x00670733,0x00868693,0xfff80813,0xfe0816e3]
def checkCode (l : Layer) : List (BitVec 32) :=
  if l = .two then [0x01373393,0x36039063] else [0x01473393,0x3c039663]
def maskCode (l : Layer) : List (BitVec 32) :=
  [if l = .two then 0x1ff00393 else 0x3ff00393,0x00771663]
def refusalCode (l : Layer) : List (BitVec 32) :=
  [0x02813383,0x00138393,0x02713423,0x00e3b393,
    match l with | .one => 0xb60396e3 | .two => 0xbc039ce3 | .three => 0xb4039ce3]

private theorem setup_at (l : Layer) : CodeAt image (entryPC l) (setupCode l) := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
private theorem loop_at (l : Layer) : CodeAt image (countPC l) (loopCode l) := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
private theorem check_at (l : Layer) : CodeAt image (checkPC l) (checkCode l) := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
private theorem reset_at (l : Layer) : CodeAt image (resetPC l) [0x00000713] := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem rows_at (l : Layer) : CodeAt image (rowsPC l) (tableCode 0 (table l)) := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
private theorem mask_at (l : Layer) : CodeAt image (maskPC l) (maskCode l) := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
private theorem refuse_at (l : Layer) : CodeAt image (refusePC l) (refusalCode l) := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem no_at (l : Layer) : CodeAt image (noPC l) (endCode 0) := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem yes_at (l : Layer) : CodeAt image (maskPC l + 8) (endCode 1) := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem stop_at (l : Layer) : CodeAt image (refusePC l + 20) (endCode 4) := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

abbrev begin1.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r1 := (.reg .x31), r13 := (.c 0x42000#64), r14 := (.c 0#64), r15 := (.c 42#64), r16 := (.c 22#64) }, [], []⟩, (.c 0x280c#64), .fuel, 5, 5⟩
theorem begin1 : (symRun {} (setupCode .one) (entryPC .one) 5) = some begin1.res := by rfl
abbrev begin2.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r1 := (.reg .x31), r13 := (.c 0x42000#64), r14 := (.c 0#64), r15 := (.c 53#64), r16 := (.c 21#64) }, [], []⟩, (.c 0x2dd4#64), .fuel, 5, 5⟩
theorem begin2 : (symRun {} (setupCode .two) (entryPC .two) 5) = some begin2.res := by rfl
abbrev begin3.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r1 := (.reg .x31), r13 := (.c 0x42000#64), r14 := (.c 0#64), r15 := (.c 42#64), r16 := (.c 22#64) }, [], []⟩, (.c 0x3338#64), .fuel, 5, 5⟩
theorem begin3 : (symRun {} (setupCode .three) (entryPC .three) 5) = some begin3.res := by rfl
abbrev turn1.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.ld (.reg .x13))
  let e1 : E := (.bin .sltu e0 (.reg .x15))
  let e2 : E := (.bin .add (.reg .x16) (.c 0xffffffffffffffff#64))
  ⟨⟨{ RegFile.init with r6 := e1, r13 := (.bin .add (.reg .x13) (.c 8#64)), r14 := (.bin .add (.reg .x14) e1), r16 := e2 }, [], [.valid ⟨(some (.reg .x13)), 0#64⟩ 8]⟩, (.ite .ne e2 (.c 0#64) (.c 0x280c#64) (.c 0x2824#64)), .branch, 6, 6⟩
theorem turn1 : (symRun {} (loopCode .one) (countPC .one) 6) = some turn1.res := by rfl
abbrev turn2.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.ld (.reg .x13))
  let e1 : E := (.bin .sltu e0 (.reg .x15))
  let e2 : E := (.bin .add (.reg .x16) (.c 0xffffffffffffffff#64))
  ⟨⟨{ RegFile.init with r6 := e1, r13 := (.bin .add (.reg .x13) (.c 8#64)), r14 := (.bin .add (.reg .x14) e1), r16 := e2 }, [], [.valid ⟨(some (.reg .x13)), 0#64⟩ 8]⟩, (.ite .ne e2 (.c 0#64) (.c 0x2dd4#64) (.c 0x2dec#64)), .branch, 6, 6⟩
theorem turn2 : (symRun {} (loopCode .two) (countPC .two) 6) = some turn2.res := by rfl
abbrev turn3.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.ld (.reg .x13))
  let e1 : E := (.bin .add (.reg .x16) (.c 0xffffffffffffffea#64))
  let e2 : E := (.bin .sltu e1 (.c 1#64))
  let e3 : E := (.bin .add e0 e2)
  let e4 : E := (.bin .sltu e3 (.reg .x15))
  let e5 : E := (.bin .add (.reg .x16) (.c 0xffffffffffffffff#64))
  ⟨⟨{ RegFile.init with r6 := e4, r7 := e2, r13 := (.bin .add (.reg .x13) (.c 8#64)), r14 := (.bin .add (.reg .x14) e4), r16 := e5 }, [], [.valid ⟨(some (.reg .x13)), 0#64⟩ 8]⟩, (.ite .ne e5 (.c 0#64) (.c 0x3338#64) (.c 0x335c#64)), .branch, 9, 9⟩
theorem turn3 : (symRun {} (loopCode .three) (countPC .three) 9) = some turn3.res := by rfl
abbrev check1.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sltu (.reg .x14) (.c 20#64))
  ⟨⟨{ RegFile.init with r7 := e0 }, [], []⟩, (.ite .ne e0 (.c 0#64) (.c 0x2bf4#64) (.c 0x282c#64)), .branch, 2, 2⟩
theorem check1 : (symRun {} (checkCode .one) (checkPC .one) 2) = some check1.res := by rfl
abbrev check2.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sltu (.reg .x14) (.c 19#64))
  ⟨⟨{ RegFile.init with r7 := e0 }, [], []⟩, (.ite .ne e0 (.c 0#64) (.c 0x3150#64) (.c 0x2df4#64)), .branch, 2, 2⟩
theorem check2 : (symRun {} (checkCode .two) (checkPC .two) 2) = some check2.res := by rfl
abbrev check3.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sltu (.reg .x14) (.c 20#64))
  ⟨⟨{ RegFile.init with r7 := e0 }, [], []⟩, (.ite .ne e0 (.c 0#64) (.c 0x372c#64) (.c 0x3364#64)), .branch, 2, 2⟩
theorem check3 : (symRun {} (checkCode .three) (checkPC .three) 2) = some check3.res := by rfl
abbrev mask1.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r7 := (.c 0x3ff#64) }, [], []⟩, (.ite .ne (.reg .x14) (.c 0x3ff#64) (.c 0x2bf4#64) (.c 0x2bec#64)), .branch, 2, 2⟩
theorem mask1 : (symRun {} (maskCode .one) (maskPC .one) 2) = some mask1.res := by rfl
abbrev mask2.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r7 := (.c 0x1ff#64) }, [], []⟩, (.ite .ne (.reg .x14) (.c 0x1ff#64) (.c 0x3150#64) (.c 0x3148#64)), .branch, 2, 2⟩
theorem mask2 : (symRun {} (maskCode .two) (maskPC .two) 2) = some mask2.res := by rfl
abbrev mask3.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r7 := (.c 0x3ff#64) }, [], []⟩, (.ite .ne (.reg .x14) (.c 0x3ff#64) (.c 0x372c#64) (.c 0x3724#64)), .branch, 2, 2⟩
theorem mask3 : (symRun {} (maskCode .three) (maskPC .three) 2) = some mask3.res := by rfl
abbrev refuse1.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x2) (.c 40#64))
  let e1 : E := (.ld e0)
  let e2 : E := (.bin .add e1 (.c 1#64))
  let e3 : E := (.bin .sltu e2 (.c 14#64))
  ⟨⟨{ RegFile.init with r7 := e3 }, [(⟨(some (.reg .x2)), 40#64⟩, e2)], [.valid ⟨(some (.reg .x2)), 40#64⟩ 8]⟩, (.ite .ne e3 (.c 0#64) (.c 0x2770#64) (.c 0x2c08#64)), .branch, 5, 5⟩
theorem refuse1 : (symRun {} (refusalCode .one) (refusePC .one) 5) = some refuse1.res := by rfl
abbrev refuse2.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x2) (.c 40#64))
  let e1 : E := (.ld e0)
  let e2 : E := (.bin .add e1 (.c 1#64))
  let e3 : E := (.bin .sltu e2 (.c 14#64))
  ⟨⟨{ RegFile.init with r7 := e3 }, [(⟨(some (.reg .x2)), 40#64⟩, e2)], [.valid ⟨(some (.reg .x2)), 40#64⟩ 8]⟩, (.ite .ne e3 (.c 0#64) (.c 0x2d38#64) (.c 0x3164#64)), .branch, 5, 5⟩
theorem refuse2 : (symRun {} (refusalCode .two) (refusePC .two) 5) = some refuse2.res := by rfl
abbrev refuse3.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x2) (.c 40#64))
  let e1 : E := (.ld e0)
  let e2 : E := (.bin .add e1 (.c 1#64))
  let e3 : E := (.bin .sltu e2 (.c 14#64))
  ⟨⟨{ RegFile.init with r7 := e3 }, [(⟨(some (.reg .x2)), 40#64⟩, e2)], [.valid ⟨(some (.reg .x2)), 40#64⟩ 8]⟩, (.ite .ne e3 (.c 0#64) (.c 0x3294#64) (.c 0x3740#64)), .branch, 5, 5⟩
theorem refuse3 : (symRun {} (refusalCode .three) (refusePC .three) 5) = some refuse3.res := by rfl

variable {s t : MachineState}

theorem beginCount (l : Layer) (here : s.pc = entryPC l) :
    ∃ t, Steps image s 5 5 t ∧ t.pc = countPC l ∧ Restored s t ∧
      t.getReg .x13 = 0x42000 ∧ t.getReg .x14 = 0 ∧ t.getReg .x15 = word (top l) ∧
      t.getReg .x16 = word (size l) := by
  cases l
  · exact ⟨_,symRun_sound begin1 (setup_at .one) s here True.intro,rfl,⟨rfl,rfl,fun _ => rfl⟩,
      rfl,rfl,rfl,rfl⟩
  · exact ⟨_,symRun_sound begin2 (setup_at .two) s here True.intro,rfl,⟨rfl,rfl,fun _ => rfl⟩,
      rfl,rfl,rfl,rfl⟩
  · exact ⟨_,symRun_sound begin3 (setup_at .three) s here True.intro,rfl,⟨rfl,rfl,fun _ => rfl⟩,
      rfl,rfl,rfl,rfl⟩

def adjusted (l : Layer) (d count : Word) : Word :=
  if l = .three then d + (if (count + 18446744073709551594).ult 1 then 1 else 0) else d

structure Turn (l : Layer) (s t : MachineState) : Prop where
  pc : t.pc = if s.getReg .x16 + 18446744073709551615 != 0 then countPC l else checkPC l
  link : t.getReg .x1 = s.getReg .x1
  base : t.getReg .x2 = s.getReg .x2
  ptr : t.getReg .x13 = s.getReg .x13 + 8
  acc : t.getReg .x14 = s.getReg .x14 +
    (if (adjusted l (s.getMem (s.getReg .x13)) (s.getReg .x16)).ult (s.getReg .x15) then 1 else 0)
  top : t.getReg .x15 = s.getReg .x15
  left : t.getReg .x16 = s.getReg .x16 + 18446744073709551615
  mem : ∀ a, t.getMem a = s.getMem a

theorem turn (l : Layer) (here : s.pc = countPC l) (ok : accessValid (s.getReg .x13) 8 = true) :
    ∃ t, Steps image s (turnCost l) (turnCost l) t ∧ Turn l s t := by
  cases l
  · refine ⟨_,symRun_sound turn1 (loop_at .one) s here ?_,⟨?_,rfl,rfl,rfl,rfl,rfl,rfl,fun _ => rfl⟩⟩
    · simpa only [Result.obligs, turn1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
        BinOp.eval, BitVec.add_zero] using ok
    · simp only [Result.toState_pc,turn1.res,E.eval,CmpOp.eval,BinOp.eval]
      rfl
  · refine ⟨_,symRun_sound turn2 (loop_at .two) s here ?_,⟨?_,rfl,rfl,rfl,rfl,rfl,rfl,fun _ => rfl⟩⟩
    · simpa only [Result.obligs, turn2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
        BinOp.eval, BitVec.add_zero] using ok
    · simp only [Result.toState_pc,turn2.res,E.eval,CmpOp.eval,BinOp.eval]
      rfl
  · refine ⟨_,symRun_sound turn3 (loop_at .three) s here ?_,⟨?_,rfl,rfl,rfl,rfl,rfl,rfl,fun _ => rfl⟩⟩
    · simpa only [Result.obligs, turn3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
        BinOp.eval, BitVec.add_zero] using ok
    · simp only [Result.toState_pc,turn3.res,E.eval,CmpOp.eval,BinOp.eval]
      rfl

theorem checkCount (l : Layer) (here : s.pc = checkPC l) :
    ∃ t, Steps image s 2 2 t ∧ Keeps s t ∧
      t.pc = if (s.getReg .x14).toNat < size l - 2 then refusePC l else resetPC l := by
  cases l
  · refine ⟨_,symRun_sound check1 (check_at .one) s here True.intro,⟨rfl,rfl,rfl,fun _ => rfl⟩,?_⟩
    change (if (if (s.getReg .x14).ult 20 then (1 : Word) else 0) != 0 then _ else _) = _
    by_cases h : (s.getReg .x14).toNat < 20 <;> simp [BitVec.ult,size,extra,h] <;> rfl
  · refine ⟨_,symRun_sound check2 (check_at .two) s here True.intro,⟨rfl,rfl,rfl,fun _ => rfl⟩,?_⟩
    change (if (if (s.getReg .x14).ult 19 then (1 : Word) else 0) != 0 then _ else _) = _
    by_cases h : (s.getReg .x14).toNat < 19 <;> simp [BitVec.ult,size,extra,h] <;> rfl
  · refine ⟨_,symRun_sound check3 (check_at .three) s here True.intro,⟨rfl,rfl,rfl,fun _ => rfl⟩,?_⟩
    change (if (if (s.getReg .x14).ult 20 then (1 : Word) else 0) != 0 then _ else _) = _
    by_cases h : (s.getReg .x14).toNat < 20 <;> simp [BitVec.ult,size,extra,h] <;> rfl

theorem clear (l : Layer) (here : s.pc = resetPC l) :
    Steps image s 1 1 ((s.setReg .x14 0).setPC (rowsPC l)) := by
  have op : fetch image s = some (.base (.ADDI .x14 .x0 0)) := (CodeAt.fetch (reset_at l) s here).trans rfl
  have next : s.pc + 4 = rowsPC l := by rw [here]; cases l <;> rfl
  have eq : ordinaryStep s (.base (.ADDI .x14 .x0 0)) = some ((s.setReg .x14 0).setPC (s.pc+4)) := rfl
  rw [next] at eq
  exact .step op eq (.refl _)

theorem compareMask (l : Layer) (here : s.pc = maskPC l) :
    ∃ t, Steps image s 2 2 t ∧ Keeps s t ∧
      t.pc = if s.getReg .x14 != full l then refusePC l else maskPC l + 8 := by
  cases l
  · exact ⟨_,symRun_sound mask1 (mask_at .one) s here True.intro,⟨rfl,rfl,rfl,fun _ => rfl⟩,rfl⟩
  · exact ⟨_,symRun_sound mask2 (mask_at .two) s here True.intro,⟨rfl,rfl,rfl,fun _ => rfl⟩,rfl⟩
  · exact ⟨_,symRun_sound mask3 (mask_at .three) s here True.intro,⟨rfl,rfl,rfl,fun _ => rfl⟩,rfl⟩

theorem refused (l : Layer) (here : s.pc = refusePC l) (base : s.getReg .x2 = 0x18d0) :
    ∃ t, Steps image s 5 5 t ∧
      t.pc = (if (s.getMem 0x18f8 + 1).toNat < 14 then noPC l else refusePC l + 20) ∧
      t.getReg .x1 = s.getReg .x1 ∧ t.getReg .x2 = s.getReg .x2 ∧
      ∀ a, t.getMem a = if a = 0x18f8 then s.getMem 0x18f8 + 1 else s.getMem a := by
  cases l
  · refine ⟨_,symRun_sound refuse1 (refuse_at .one) s here ?_,?_,rfl,rfl,?_⟩
    · simp only [Result.obligs,refuse1.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,base]
      decide
    · simp only [Result.toState_pc,refuse1.res,E.eval,CmpOp.eval,BinOp.eval,base,
        BitVec.ult,decide_eq_true_eq]
      change (if (if (s.getMem 0x18f8 + 1).toNat < 14 then (1 : Word) else 0) != 0
        then noPC .one else refusePC .one + 20) = _
      by_cases h : (s.getMem 0x18f8 + 1).toNat < 14 <;> simp only [h, ↓reduceIte] <;> rfl
    · intro a
      simp only [Result.toState_getMem,refuse1.res,memEval,Addr.eval,E.eval,BinOp.eval,base]
      rfl
  · refine ⟨_,symRun_sound refuse2 (refuse_at .two) s here ?_,?_,rfl,rfl,?_⟩
    · simp only [Result.obligs,refuse2.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,base]
      decide
    · simp only [Result.toState_pc,refuse2.res,E.eval,CmpOp.eval,BinOp.eval,base,
        BitVec.ult,decide_eq_true_eq]
      change (if (if (s.getMem 0x18f8 + 1).toNat < 14 then (1 : Word) else 0) != 0
        then noPC .two else refusePC .two + 20) = _
      by_cases h : (s.getMem 0x18f8 + 1).toNat < 14 <;> simp only [h, ↓reduceIte] <;> rfl
    · intro a
      simp only [Result.toState_getMem,refuse2.res,memEval,Addr.eval,E.eval,BinOp.eval,base]
      rfl
  · refine ⟨_,symRun_sound refuse3 (refuse_at .three) s here ?_,?_,rfl,rfl,?_⟩
    · simp only [Result.obligs,refuse3.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,base]
      decide
    · simp only [Result.toState_pc,refuse3.res,E.eval,CmpOp.eval,BinOp.eval,base,
        BitVec.ult,decide_eq_true_eq]
      change (if (if (s.getMem 0x18f8 + 1).toNat < 14 then (1 : Word) else 0) != 0
        then noPC .three else refusePC .three + 20) = _
      by_cases h : (s.getMem 0x18f8 + 1).toNat < 14 <;> simp only [h, ↓reduceIte] <;> rfl
    · intro a
      simp only [Result.toState_getMem,refuse3.res,memEval,Addr.eval,E.eval,BinOp.eval,base]
      rfl

end Alias29.U2752.Signer.UpperScreen
