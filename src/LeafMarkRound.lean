import LeafMarkStore
import FoldRoundCode

/-! The plain-chain branch and the HT3 HASH round shared by both
images. The header proof also applies after an absorbing pair has
been loaded. It takes the live x15 and four padding words as inputs. -/

namespace Alias29.U2752.LeafMark
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Wire (mkQuery)
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 1100000

def plainCode : List (BitVec 32) := [0x00d4ba13, 0x0e0a1063]
def postCode (m : Mode) := replyCode ++ [if m = .sign then 0xebdff06f else 0xed1ff06f]

abbrev plainK.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sltu (.reg .x9) (.c 13#64))
  ⟨⟨{ RegFile.init with r20 := e0 }, [], []⟩, (.ite .ne e0 (.c 0#64) (.c 0x199c#64) (.c 0x18c0#64)), .branch, 2, 2⟩
theorem plainK : (symRun {} plainCode 6328 2) = some plainK.res := by rfl
abbrev plainS.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sltu (.reg .x9) (.c 13#64))
  ⟨⟨{ RegFile.init with r20 := e0 }, [], []⟩, (.ite .ne e0 (.c 0#64) (.c 0x6090#64) (.c 0x5fb4#64)), .branch, 2, 2⟩
theorem plainS : (symRun {} plainCode 24492 2) = some plainS.res := by rfl
abbrev pack.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sll (.reg .x15) (.c 40#64))
  let e1 : E := (.bin .sll (.reg .x29) (.c 33#64))
  let e2 : E := (.bin .or e0 e1)
  let e3 : E := (.bin .or e2 (.reg .x30))
  ⟨⟨{ RegFile.init with r15 := e3, r20 := e1 }, [(⟨(some (.reg .x10)), 24#64⟩, (.reg .x14)), (⟨(some (.reg .x10)), 16#64⟩, (.reg .x13)), (⟨(some (.reg .x10)), 0#64⟩, e3)], [.valid ⟨(some (.reg .x10)), 24#64⟩ 8, .valid ⟨(some (.reg .x10)), 16#64⟩ 8, .valid ⟨(some (.reg .x10)), 0#64⟩ 8]⟩, (.c 0x101c#64), .fuel, 7, 7⟩
theorem pack : (symRun {} headerCode 0x1000 7) = some pack.res := by rfl
abbrev postK.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x12) (.c 16#64))
  let e1 : E := (.ld e0)
  let e2 : E := (.bin .remu e1 (.reg .x26))
  let e3 : E := (.bin .sll e2 (.c 57#64))
  ⟨⟨{ RegFile.init with r13 := (.ld (.reg .x12)), r14 := (.bin .or (.bin .srl (.bin .sll (.ld (.bin .add (.reg .x12) (.c 8#64))) (.c 7#64)) (.c 7#64)) e3), r15 := (.bin .srl e2 (.c 7#64)), r20 := e3, r29 := (.bin .add (.reg .x29) (.c 1#64)) }, [], [.valid ⟨(some (.reg .x12)), 16#64⟩ 8, .valid ⟨(some (.reg .x12)), 8#64⟩ 8, .valid ⟨(some (.reg .x12)), 0#64⟩ 8]⟩, (.c 0x18b4#64), .jump, 11, 14⟩
theorem postK : (symRun {} (postCode .keygen) 6588 11) = some postK.res := by rfl
abbrev postS.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x12) (.c 16#64))
  let e1 : E := (.ld e0)
  let e2 : E := (.bin .remu e1 (.reg .x26))
  let e3 : E := (.bin .sll e2 (.c 57#64))
  ⟨⟨{ RegFile.init with r13 := (.ld (.reg .x12)), r14 := (.bin .or (.bin .srl (.bin .sll (.ld (.bin .add (.reg .x12) (.c 8#64))) (.c 7#64)) (.c 7#64)) e3), r15 := (.bin .srl e2 (.c 7#64)), r20 := e3, r29 := (.bin .add (.reg .x29) (.c 1#64)) }, [], [.valid ⟨(some (.reg .x12)), 16#64⟩ 8, .valid ⟨(some (.reg .x12)), 8#64⟩ 8, .valid ⟨(some (.reg .x12)), 0#64⟩ 8]⟩, (.c 0x5f94#64), .jump, 11, 14⟩
theorem postS : (symRun {} (postCode .sign) 24752 11) = some postS.res := by rfl

def selection : Mode → Result | .keygen => plainK.res | .sign => plainS.res
def after : Mode → Result | .keygen => postK.res | .sign => postS.res

private theorem plain_at (m : Mode) : CodeAt m.image (m.test + 4) plainCode :=
  CodeAt.sub (test_at m) 1 2 (by decide)

private theorem header_at (m : Mode) : CodeAt m.image m.header headerCode := by
  cases m with
  | keygen => exact CodeAt.sub (tail_at .keygen) 0 7 (by decide)
  | sign => exact CodeAt.sub (tail_at .sign) 0 7 (by decide)

private theorem after_at (m : Mode) : CodeAt m.image (m.header + 32) (postCode m) := by
  cases m with
  | keygen => exact CodeAt.sub (tail_at .keygen) 8 11 (by decide)
  | sign => exact CodeAt.sub (tail_at .sign) 8 11 (by decide)

variable {m : Mode} {s u : MachineState} {d : Nat}

/-- The first thirteen chains skip the pair loads. The other nine
continue at the first instruction of the pair selector. -/
theorem select_run (pc : s.pc = m.test + 4) (digit : s.getReg .x9 = BitVec.ofNat 64 d)
    (hd : d < 22) :
    ∃ u, Steps m.image s 2 2 u ∧ u.pc = (if d < 13 then m.header else m.test + 12) ∧
      RegsPreserved [.x20] s u ∧ ∀ a, u.getMem a = s.getMem a := by
  have trace : Steps m.image s 2 2 ((selection m).toState s) := by
    cases m with
    | keygen => exact symRun_sound plainK (plain_at .keygen) s pc (by trivial)
    | sign => exact symRun_sound plainS (plain_at .sign) s pc (by trivial)
  refine ⟨_, trace, ?_, SymState.regsPreserved (st := (selection m).st)
    (by cases m <;> decide) s _, by cases m <;> exact fun _ => rfl⟩
  have branch : ((selection m).toState s).pc =
      if ((if (s.getReg .x9).ult 13 then 1#64 else 0#64) != 0)
      then m.header else m.test + 12 := by cases m <;> rfl
  rw [branch, digit]
  simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show d < 2^64 by omega), show (13 : Word).toNat = 13 from rfl]
  by_cases h : d < 13 <;> simp [h]

structure Ports (s : MachineState) : Prop where
  mode : s.getReg .x5 = 0
  input : s.getReg .x10 = 0x2000
  len : s.getReg .x11 = 64
  output : s.getReg .x12 = 0x2040
  radix : s.getReg .x26 = 131

def packet (s : MachineState) (j : Nat) : Word :=
  if j = 0 then (s.getReg .x15 <<< (40 : Nat)) |||
    (s.getReg .x29 <<< (33 : Nat)) ||| s.getReg .x30
  else if j = 2 then s.getReg .x13
  else if j = 3 then s.getReg .x14
  else s.getMem (0x2000 + BitVec.ofNat 64 (8*j))

/-- The header writes only offsets 0, 16 and 24. In particular the
tree index at offset 8 survives every HASH setup. -/
theorem header_tree (pc : s.pc = m.header) (ports : Ports s) :
    ∃ u, Steps m.image s 7 7 u ∧ u.pc = m.header + 28 ∧
      fetch m.image u = some (.base .ECALL) ∧ Ports u ∧ hashArgumentsValid u = true ∧
      hashInput u = mkQuery 1 le_rfl (packet s) ∧ RegsPreserved [.x15,.x20] s u ∧
      ∀ a : Word, a.toNat < 0x2000 ∨ 0x2020 ≤ a.toNat ∨ a.toNat = 0x2008 → u.getMem a = s.getMem a := by
  have ok : pack.res.obligs s := by
    simp only [Result.obligs, pack.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, ports.input]
    decide
  let u := pack.res.st.toState s (pack.res.pc.eval s + (m.header - 0x1000#64))
  have run : Steps m.image s 7 7 u :=
    symRun_reloc pack (by decide) (header_at m) s pc ok
  have here : u.pc = m.header + 28 := by cases m <;> rfl
  have p : Ports u := ⟨ports.mode, ports.input, ports.len, ports.output, ports.radix⟩
  have mem (a : Word) : u.getMem a =
      if a = s.getReg .x10 + 24 then s.getReg .x14 else
      if a = s.getReg .x10 + 16 then s.getReg .x13 else
      if a = s.getReg .x10 + 0 then packet s 0 else s.getMem a := rfl
  rw [ports.input] at mem
  refine ⟨u, run, here, (CodeAt.fetch_at (tail_at m) 7 _ (by cases m <;> rfl) u here).trans
    decode_ecall, p, ?_, ?_, SymState.regsPreserved (st := pack.res.st) (by decide) s _, ?_⟩
  · rw [hashArgumentsValid, p.input, p.len, p.output]
    decide
  · apply hashInput_eq_mkQuery u 0x2000 1 le_rfl (packet s) p.input p.len (by decide) (by decide)
    intro j hj
    rw [mem]
    interval_cases j <;> rfl
  · intro a ha
    rw [mem, if_neg (by rintro rfl; revert ha; decide), if_neg (by rintro rfl; revert ha; decide),
      if_neg (by rintro rfl; revert ha; decide)]

theorem header_run (pc : s.pc = m.header) (ports : Ports s) :
    ∃ u, Steps m.image s 7 7 u ∧ u.pc = m.header + 28 ∧
      fetch m.image u = some (.base .ECALL) ∧ Ports u ∧ hashArgumentsValid u = true ∧
      hashInput u = mkQuery 1 le_rfl (packet s) ∧ RegsPreserved [.x15,.x20] s u ∧
      ∀ a : Word, a.toNat < 0x2000 ∨ 0x2020 ≤ a.toNat → u.getMem a = s.getMem a := by
  obtain ⟨u, run, here, op, p, valid, query, regs, frame⟩ := header_tree pc ports
  exact ⟨u, run, here, op, p, valid, query, regs, fun a ha => frame a (by omega)⟩

def live (s : MachineState) (x : BitVec 129) :=
  FoldRound.Represents (s.getReg .x13) (s.getReg .x14) (s.getReg .x15) x

def scratch : List Reg := [.x13,.x14,.x15,.x20,.x29]

theorem answer_run (pc : u.pc = m.header + 28) (ports : Ports u) (a : BitVec 256) :
    ∃ v, Steps m.image (writeHash u a) 11 14 v ∧ v.pc = m.mark ∧
      v.getReg .x29 = u.getReg .x29 + 1 ∧ live v (FoldRound.result a) ∧
      RegsPreserved scratch u v ∧
      ∀ w : Word, w.toNat < 0x2040 ∨ 0x2060 ≤ w.toNat → v.getMem w = u.getMem w := by
  let b := writeHash u a
  have next : b.pc = m.header + 32 := by
    change u.pc + 4 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have dest : b.getReg .x12 = 0x2040 := ports.output
  have ok : (after m).obligs b := by
    cases m <;> simp only [after, Result.obligs, postK.res, postS.res, Oblig.all,
      Oblig.holds, Addr.eval, E.eval, dest] <;> decide
  let v := (after m).toState b
  have run : Steps m.image b 11 14 v := by
    cases m with
    | keygen => exact symRun_sound postK (after_at .keygen) b next ok
    | sign => exact symRun_sound postS (after_at .sign) b next ok
  have answer : b.getMem (b.getReg .x12) = a.extractLsb' 0 64 ∧
      b.getMem (b.getReg .x12 + 8) = a.extractLsb' 64 64 ∧
      b.getMem (b.getReg .x12 + 16) = a.extractLsb' 128 64 := by
    rw [dest]
    unfold b writeHash
    rw [ports.output]
    exact ⟨rfl,rfl,rfl⟩
  refine ⟨v, run, by cases m <;> rfl, by cases m <;> rfl, ?_, ?_, ?_⟩
  · let q := rv64_remu (b.getMem (b.getReg .x12 + 16)) (b.getReg .x26)
    have repr : FoldRound.Represents (b.getMem (b.getReg .x12))
        ((((b.getMem (b.getReg .x12 + 8)) <<< (7 : Nat)) >>> (7 : Nat)) ||| (q <<< (57 : Nat)))
        (q >>> (7 : Nat)) (FoldRound.result a) := by
      unfold q
      rw [answer.1, answer.2.1, answer.2.2, show b.getReg .x26 = 131 from ports.radix]
      exact FoldRound.result_rep a
    cases m <;> exact repr
  · have keep : RegsPreserved scratch b v :=
      SymState.regsPreserved (st := (after m).st) (by cases m <;> decide) b _
    intro r hr
    exact (keep r hr).trans (by cases r <;> rfl)
  · intro w hw
    have noStore : v.getMem w = b.getMem w := by cases m <;> rfl
    rw [noStore]
    unfold b writeHash
    rw [MachineState.getMem_setPC, ports.output]
    simp only [MachineState.writeWords]
    repeat' rw [MachineState.getMem_setMem_ne]
    all_goals rintro rfl; revert hw; decide

#print axioms select_run
#print axioms header_run
#print axioms answer_run
end Alias29.U2752.LeafMark
