import SignPackInsert

/-! Split one 192-bit field on the 2,752-byte signer. Count the checks
for discarded bits, including the separate zero-width branch. -/

namespace Alias29.U2752.Signer.PackDigit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 21000
set_option maxHeartbeats 1300000

def first (s : MachineState) := s.getMem (s.getReg .x3)
def second (s : MachineState) := s.getMem (s.getReg .x3 + 8)
def third (s : MachineState) := s.getMem (s.getReg .x3 + 16)

def field (s : MachineState) : BitVec 192 := third s ++ (second s ++ first s)

def room (s : MachineState) :=
  0x70000 ≤ (s.getReg .x3).toNat ∧ (s.getReg .x3).toNat ≤ 0x710c8 ∧ (s.getReg .x3).toNat % 8 = 0

def trim (a : Word) (k : Nat) := (a <<< (64-k)) >>> (64-k)
def combine (a b : Word) (k : Nat) := (a >>> k) ||| (b <<< (64-k))
def low (s : MachineState) (w : Nat) := if w < 64 then trim (first s) w else first s
def mid (s : MachineState) (w : Nat) := if w < 64 then 0 else trim (second s) (w%64)
def high (s : MachineState) (w : Nat) :=
  if w < 64 then combine (first s) (second s) w else combine (second s) (third s) (w%64)
def Checked (s : MachineState) (w : Nat) :=
  if w < 64 then third s = 0 ∧ second s >>> w = 0 else third s >>> (w%64) = 0
def splitCost (w : Nat) := if w = 0 then 12 else if w < 64 then 18 else 14
def failureCost (s : MachineState) (w : Nat) :=
  if w < 64 then (if third s = 0 then 10 else 8) else 9

namespace Split

def fetchCode : List (BitVec 32) :=
  [0x0001b583, 0x0081b603, 0x0101b683, 0xfe818193, 0x406007b3, 0x04033813, 0x02080863]
def checkTop : List (BitVec 32) := [0xfc069ee3]
def checkMid : List (BitVec 32) := [0x00665833, 0xfc081ae3]
def routeCode : List (BitVec 32) := [0x0065d733, 0x08030463]
def narrowCode : List (BitVec 32) :=
  [0x00f61833, 0x01076733, 0x00f595b3, 0x00f5d5b3, 0x00000613, 0x0200006f]
def checkWide : List (BitVec 32) := [0x0066d833, 0xfa0816e3]
def wideCode : List (BitVec 32) := [0x00665733, 0x00f69833, 0x01076733, 0x00f61633, 0x00f65633]

abbrev readField.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sltu (.reg .x6) (.c 64#64))
  ⟨⟨{ RegFile.init with r3 := (.bin .add (.reg .x3) (.c 0xffffffffffffffe8#64)), r11 := (.ld (.reg .x3)), r12 := (.ld (.bin .add (.reg .x3) (.c 8#64))), r13 := (.ld (.bin .add (.reg .x3) (.c 16#64))), r15 := (.bin .sub (.c 0#64) (.reg .x6)), r16 := e0 }, [], [.valid ⟨(some (.reg .x3)), 16#64⟩ 8, .valid ⟨(some (.reg .x3)), 8#64⟩ 8, .valid ⟨(some (.reg .x3)), 0#64⟩ 8]⟩, (.ite .eq e0 (.c 0#64) (.c 0x692c#64) (.c 0x6900#64)), .branch, 7, 7⟩
theorem readField : (symRun {} fetchCode 0x68e4#64 7) = some readField.res := by rfl
abbrev testTop.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨RegFile.init, [], []⟩, (.ite .ne (.reg .x13) (.c 0#64) (.c 0x68dc#64) (.c 0x6904#64)), .branch, 1, 1⟩
theorem testTop : (symRun {} checkTop 0x6900#64 1) = some testTop.res := by rfl
abbrev testMid.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .srl (.reg .x12) (.reg .x6))
  ⟨⟨{ RegFile.init with r16 := e0 }, [], []⟩, (.ite .ne e0 (.c 0#64) (.c 0x68dc#64) (.c 0x690c#64)), .branch, 2, 2⟩
theorem testMid : (symRun {} checkMid 0x6904#64 2) = some testMid.res := by rfl
abbrev route.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r14 := (.bin .srl (.reg .x11) (.reg .x6)) }, [], []⟩, (.ite .eq (.reg .x6) (.c 0#64) (.c 0x6998#64) (.c 0x6914#64)), .branch, 2, 2⟩
theorem route : (symRun {} routeCode 0x690c#64 2) = some route.res := by rfl
abbrev narrow.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sll (.reg .x12) (.reg .x15))
  ⟨⟨{ RegFile.init with r11 := (.bin .srl (.bin .sll (.reg .x11) (.reg .x15)) (.reg .x15)), r12 := (.c 0#64), r14 := (.bin .or (.reg .x14) e0), r16 := e0 }, [], []⟩, (.c 0x6948#64), .jump, 6, 6⟩
theorem narrow : (symRun {} narrowCode 0x6914#64 6) = some narrow.res := by rfl
abbrev testWide.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .srl (.reg .x13) (.reg .x6))
  ⟨⟨{ RegFile.init with r16 := e0 }, [], []⟩, (.ite .ne e0 (.c 0#64) (.c 0x68dc#64) (.c 0x6934#64)), .branch, 2, 2⟩
theorem testWide : (symRun {} checkWide 0x692c#64 2) = some testWide.res := by rfl
abbrev wide.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sll (.reg .x13) (.reg .x15))
  ⟨⟨{ RegFile.init with r12 := (.bin .srl (.bin .sll (.reg .x12) (.reg .x15)) (.reg .x15)), r14 := (.bin .or (.bin .srl (.reg .x12) (.reg .x6)) e0), r16 := e0 }, [], []⟩, (.c 0x6948#64), .fuel, 5, 5⟩
theorem wide : (symRun {} wideCode 0x6934#64 5) = some wide.res := by rfl

private theorem code_at : CodeAt image 0x68e4
    (fetchCode ++ checkTop ++ checkMid ++ routeCode ++ narrowCode ++ checkWide ++ wideCode) :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

variable {s t u : MachineState} {w : Nat}

structure State (s t : MachineState) (w : Nat) : Prop where
  regs : Keep s t
  fields : t.getReg .x3 = s.getReg .x3 - 24
  cursor : t.getReg .x4 = s.getReg .x4
  width : (t.getReg .x6).toNat = w
  mem : ∀ a, t.getMem a = s.getMem a

structure Loaded (s t : MachineState) (w : Nat) : Prop extends State s t w where
  a : t.getReg .x11 = first s
  b : t.getReg .x12 = second s
  c : t.getReg .x13 = third s
  neg : t.getReg .x15 = 0 - t.getReg .x6

structure Done (s t : MachineState) (w : Nat) : Prop extends State s t w where
  pc : t.pc = if w = 0 then 0x6998 else 0x6948
  hi : t.getReg .x14 = high s w
  pair : w ≠ 0 → t.getReg .x11 = low s w ∧ t.getReg .x12 = mid s w


private theorem read (pc : s.pc = 0x68e4) (h : room s) (width : (s.getReg .x6).toNat = w) :
    ∃ t, Steps image s 7 7 t ∧ Loaded s t w ∧ t.pc = if w < 64 then 0x6900 else 0x692c := by
  have code : CodeAt image 0x68e4 fetchCode := CodeAt.sub code_at 0 7 (by decide)
  have ok : readField.res.obligs s := by
    unfold room at h
    simp only [Result.obligs, readField.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero,
      accessValid, rangeValid, Bool.and_eq_true, decide_eq_true_eq, MEMORY_BYTES,
      BitVec.toNat_add, show (8#64).toNat = 8 from rfl, show (16#64).toNat = 16 from rfl]
    omega
  refine ⟨_, symRun_sound readField code s pc ok,
    ⟨⟨by (intro r h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with e|e|e|e|e|e|e|e|e <;> subst r <;> rfl), ?_, rfl, width, fun _ => rfl⟩, rfl, rfl, rfl, rfl⟩, ?_⟩
  · rw [BitVec.sub_eq_add_neg]
    rfl
  · simp only [Result.toState_pc, readField.res, E.eval, CmpOp.eval, BinOp.eval, BitVec.ult,
      width, show (64#64).toNat = 64 from rfl, decide_eq_true_eq]
    split <;> rfl

private theorem top (pc : t.pc = 0x6900) (h : Loaded s t w) :
    ∃ u, Steps image t 1 1 u ∧ Loaded s u w ∧ u.pc = if third s = 0 then 0x6904 else 0x68dc := by
  have code : CodeAt image 0x6900 checkTop := CodeAt.sub code_at 7 1 (by decide)
  refine ⟨_, symRun_sound testTop code t pc True.intro,
    ⟨⟨h.regs.trans (by (intro r h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with e|e|e|e|e|e|e|e|e <;> subst r <;> rfl)), h.fields,h.cursor,h.width,h.mem⟩, h.a,h.b,h.c,h.neg⟩, ?_⟩
  change (if t.getReg .x13 != 0 then (0x68dc : Word) else 0x6904) = _
  rw [h.c]
  simp only [bne_iff_ne, ne_eq, ite_not]

private theorem middle (pc : t.pc = 0x6904) (h : Loaded s t w) (hw : w < 64) :
    ∃ u, Steps image t 2 2 u ∧ Loaded s u w ∧ u.pc =
      if second s >>> w = 0 then 0x690c else 0x68dc := by
  have code : CodeAt image 0x6904 checkMid := CodeAt.sub code_at 8 2 (by decide)
  refine ⟨_, symRun_sound testMid code t pc True.intro,
    ⟨⟨h.regs.trans (by (intro r h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with e|e|e|e|e|e|e|e|e <;> subst r <;> rfl)), h.fields,h.cursor,h.width,h.mem⟩, h.a,h.b,h.c,h.neg⟩, ?_⟩
  simp only [Result.toState_pc, testMid.res, E.eval, CmpOp.eval, BinOp.eval]
  change (if t.getReg .x12 >>> ((t.getReg .x6).toNat%64) != 0 then (0x68dc : Word) else 0x690c) = _
  rw [h.b, h.width, Nat.mod_eq_of_lt hw]
  simp only [bne_iff_ne, ne_eq, ite_not]

private theorem routeSmall (pc : t.pc = 0x690c) (h : Loaded s t w) (hw : w < 64) :
    ∃ u, Steps image t 2 2 u ∧ Loaded s u w ∧ u.getReg .x14 = first s >>> w ∧
      u.pc = if w = 0 then 0x6998 else 0x6914 := by
  have code : CodeAt image 0x690c routeCode := CodeAt.sub code_at 10 2 (by decide)
  refine ⟨_, symRun_sound route code t pc True.intro,
    ⟨⟨h.regs.trans (by (intro r h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with e|e|e|e|e|e|e|e|e <;> subst r <;> rfl)), h.fields,h.cursor,h.width,h.mem⟩, h.a,h.b,h.c,h.neg⟩, ?_, ?_⟩
  · change t.getReg .x11 >>> ((t.getReg .x6).toNat%64) = _
    rw [h.a,h.width,Nat.mod_eq_of_lt hw]
  · change (if t.getReg .x6 == 0 then (0x6998 : Word) else 0x6914) = _
    simp only [beq_iff_eq, BitVec.toNat_eq, h.width, show (0 : Word).toNat = 0 from rfl]

private theorem small (pc : t.pc = 0x6914) (h : Loaded s t w) (hw : w < 64) (nz : w ≠ 0)
    (carry : t.getReg .x14 = first s >>> w) :
    ∃ u, Steps image t 6 6 u ∧ Done s u w := by
  have code : CodeAt image 0x6914 narrowCode := CodeAt.sub code_at 12 6 (by decide)
  have amt : (t.getReg .x15).toNat%64 = 64-w := by
    rw [h.neg, neg_shift _ (by rw [h.width]; omega), h.width, Nat.mod_eq_of_lt hw]
  refine ⟨_, symRun_sound narrow code t pc True.intro,
    ⟨⟨h.regs.trans (by (intro r h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with e|e|e|e|e|e|e|e|e <;> subst r <;> rfl)), h.fields,h.cursor,h.width,h.mem⟩, ?_, ?_, ?_⟩⟩
  · rw [if_neg nz]
    rfl
  · change t.getReg .x14 ||| (t.getReg .x12 <<< ((t.getReg .x15).toNat%64)) = _
    rw [carry, h.b, amt, high, if_pos hw]
    rfl
  · intro _
    rw [low, mid, if_pos hw, if_pos hw]
    refine ⟨?_,rfl⟩
    change (t.getReg .x11 <<< ((t.getReg .x15).toNat%64)) >>> ((t.getReg .x15).toNat%64) = _
    rw [h.a, amt]
    rfl

private theorem largeCheck (pc : t.pc = 0x692c) (h : Loaded s t w) :
    ∃ u, Steps image t 2 2 u ∧ Loaded s u w ∧ u.pc =
      if third s >>> (w%64) = 0 then 0x6934 else 0x68dc := by
  have code : CodeAt image 0x692c checkWide := CodeAt.sub code_at 18 2 (by decide)
  refine ⟨_, symRun_sound testWide code t pc True.intro,
    ⟨⟨h.regs.trans (by (intro r h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with e|e|e|e|e|e|e|e|e <;> subst r <;> rfl)), h.fields,h.cursor,h.width,h.mem⟩, h.a,h.b,h.c,h.neg⟩, ?_⟩
  simp only [Result.toState_pc, testWide.res, E.eval, CmpOp.eval, BinOp.eval]
  change (if t.getReg .x13 >>> ((t.getReg .x6).toNat%64) != 0 then (0x68dc : Word) else 0x6934) = _
  rw [h.c, h.width]
  simp only [bne_iff_ne, ne_eq, ite_not]

private theorem large (pc : t.pc = 0x6934) (h : Loaded s t w) (hw : 64 < w) (lim : w < 128) :
    ∃ u, Steps image t 5 5 u ∧ Done s u w := by
  have code : CodeAt image 0x6934 wideCode := CodeAt.sub code_at 20 5 (by decide)
  have amt : (t.getReg .x15).toNat%64 = 64-w%64 := by
    rw [h.neg, neg_shift _ (by rw [h.width]; omega), h.width]
  have ge : ¬w < 64 := by omega
  refine ⟨_, symRun_sound wide code t pc True.intro,
    ⟨⟨h.regs.trans (by (intro r h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with e|e|e|e|e|e|e|e|e <;> subst r <;> rfl)), h.fields,h.cursor,h.width,h.mem⟩, ?_, ?_, ?_⟩⟩
  · rw [if_neg (by omega : w ≠ 0)]
    rfl
  · change (t.getReg .x12 >>> ((t.getReg .x6).toNat%64)) |||
      (t.getReg .x13 <<< ((t.getReg .x15).toNat%64)) = _
    rw [h.width, h.b, h.c, amt, high, if_neg ge]
    rfl
  · intro _
    rw [low, mid, if_neg ge, if_neg ge]
    refine ⟨h.a,?_⟩
    change (t.getReg .x12 <<< ((t.getReg .x15).toNat%64)) >>> ((t.getReg .x15).toNat%64) = _
    rw [h.b, amt]
    rfl

instance (s : MachineState) (w : Nat) : Decidable (Checked s w) := by
  unfold Checked
  split <;> infer_instance

def ResultAt (s : MachineState) (w : Nat) :=
  if Checked s w then ∃ t, Steps image s (splitCost w) (splitCost w) t ∧ Done s t w
  else ∃ t, Steps image s (failureCost s w) (failureCost s w) t ∧ State s t w ∧ t.pc = 0x68dc

theorem run (pc : s.pc = 0x68e4) (h : room s) (width : (s.getReg .x6).toNat = w)
    (lim : w < 128) (skip : w ≠ 64) : ResultAt s w := by
  obtain ⟨t, r, st, next⟩ := read pc h width
  by_cases hw : w < 64
  · obtain ⟨u,q,su,branch⟩ := top (next.trans (if_pos hw)) st
    by_cases z : third s = 0
    · obtain ⟨v,f,sv,go⟩ := middle (branch.trans (if_pos z)) su hw
      by_cases m : second s >>> w = 0
      · obtain ⟨y,g,sy,carry,jump⟩ := routeSmall (go.trans (if_pos m)) sv hw
        have ok : Checked s w := by rw [Checked, if_pos hw]; exact ⟨z,m⟩
        rw [ResultAt, if_pos ok, splitCost]
        by_cases nz : w = 0
        · rw [if_pos nz]
          refine ⟨_, ((r.trans q).trans f).trans g,
            ⟨sy.toState, ?_, ?_, fun ne => absurd nz ne⟩⟩
          · rw [jump, if_pos nz, if_pos nz]
          · rw [carry, high, if_pos hw, combine, BitVec.shiftLeft_eq_zero (by omega : 64 ≤ 64-w), BitVec.or_zero]
        · obtain ⟨x,k,out⟩ := small (jump.trans (if_neg nz)) sy hw nz carry
          rw [if_neg nz, if_pos hw]
          exact ⟨_, (((r.trans q).trans f).trans g).trans k, out⟩
      · have bad : ¬ Checked s w := by rw [Checked, if_pos hw]; exact fun hm => m hm.2
        rw [ResultAt, if_neg bad, failureCost, if_pos hw, if_pos z]
        exact ⟨_, (r.trans q).trans f, sv.toState, go.trans (if_neg m)⟩
    · have bad : ¬ Checked s w := by rw [Checked, if_pos hw]; exact fun hm => z hm.1
      rw [ResultAt, if_neg bad, failureCost, if_pos hw, if_neg z]
      exact ⟨_, r.trans q, su.toState, branch.trans (if_neg z)⟩
  · obtain ⟨u,q,su,branch⟩ := largeCheck (next.trans (if_neg hw)) st
    by_cases z : third s >>> (w%64) = 0
    · obtain ⟨v,f,out⟩ := large (branch.trans (if_pos z)) su (by omega) lim
      have ok : Checked s w := by rw [Checked, if_neg hw]; exact z
      rw [ResultAt, if_pos ok, splitCost, if_neg (by omega : w ≠ 0), if_neg hw]
      exact ⟨_, (r.trans q).trans f, out⟩
    · have bad : ¬ Checked s w := by rw [Checked, if_neg hw]; exact z
      rw [ResultAt, if_neg bad, failureCost, if_neg hw]
      exact ⟨_, r.trans q, su.toState, branch.trans (if_neg z)⟩

#print axioms run
end Split
end Alias29.U2752.Signer.PackDigit
