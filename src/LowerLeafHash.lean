import LowerLeafStore

/-! The lower plain/fold selector and one actual HASH round.
Operand loads, when present, precede this header builder. -/

namespace Alias29.U2752.LowerLeaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Wire (mkQuery mkQuery_blocks)
open Signer.Scan.Attached (Layer)
open LeafMark (Ports Runs scratch)
set_option autoImplicit false
set_option maxRecDepth 19000
set_option maxHeartbeats 1900000

private def selector (l : Layer) := (markDispatch l).drop 1
abbrev sel0.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sltu (.reg .x9) (.c 12#64))
  ⟨⟨{ RegFile.init with r20 := e0 }, [], []⟩, (.ite .ne e0 (.c 0#64) (.c 0x10d0#64) (.c 0x1008#64)), .branch, 2, 2⟩
theorem sel0 : (symRun {} (selector .ht0) 4096#64 2) = some sel0.res := by rfl
abbrev sel1.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sltu (.reg .x9) (.c 13#64))
  ⟨⟨{ RegFile.init with r20 := e0 }, [], []⟩, (.ite .ne e0 (.c 0#64) (.c 0x10e4#64) (.c 0x1008#64)), .branch, 2, 2⟩
theorem sel1 : (symRun {} (selector .ht1) 4096#64 2) = some sel1.res := by rfl
private def sel : Layer → Result | .ht1 => sel1.res | _ => sel0.res

private def post : Layer → List (BitVec 32)
  | .ht1 => LeafMark.postCode .sign
  | _ => LeafMark.postCode .keygen
abbrev back0.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x12) (.c 16#64))
  let e1 : E := (.ld e0)
  let e2 : E := (.bin .remu e1 (.reg .x26))
  let e3 : E := (.bin .sll e2 (.c 57#64))
  ⟨⟨{ RegFile.init with r13 := (.ld (.reg .x12)), r14 := (.bin .or (.bin .srl (.bin .sll (.ld (.bin .add (.reg .x12) (.c 8#64))) (.c 7#64)) (.c 7#64)) e3), r15 := (.bin .srl e2 (.c 7#64)), r20 := e3, r29 := (.bin .add (.reg .x29) (.c 1#64)) }, [], [.valid ⟨(some (.reg .x12)), 16#64⟩ 8, .valid ⟨(some (.reg .x12)), 8#64⟩ 8, .valid ⟨(some (.reg .x12)), 0#64⟩ 8]⟩, (.c 0xef8#64), .jump, 11, 14⟩
theorem back0 : (symRun {} (post .ht0) 4096#64 11) = some back0.res := by rfl
abbrev back1.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x12) (.c 16#64))
  let e1 : E := (.ld e0)
  let e2 : E := (.bin .remu e1 (.reg .x26))
  let e3 : E := (.bin .sll e2 (.c 57#64))
  ⟨⟨{ RegFile.init with r13 := (.ld (.reg .x12)), r14 := (.bin .or (.bin .srl (.bin .sll (.ld (.bin .add (.reg .x12) (.c 8#64))) (.c 7#64)) (.c 7#64)) e3), r15 := (.bin .srl e2 (.c 7#64)), r20 := e3, r29 := (.bin .add (.reg .x29) (.c 1#64)) }, [], [.valid ⟨(some (.reg .x12)), 16#64⟩ 8, .valid ⟨(some (.reg .x12)), 8#64⟩ 8, .valid ⟨(some (.reg .x12)), 0#64⟩ 8]⟩, (.c 0xee4#64), .jump, 11, 14⟩
theorem back1 : (symRun {} (post .ht1) 4096#64 11) = some back1.res := by rfl
private def back : Layer → Result | .ht1 => back1.res | _ => back0.res

def hashCode (l : Layer) := LeafMark.headerCode ++ [0x73] ++ post l

theorem hash_at (l : Layer) : CodeAt Signer.image (hashPC l) (hashCode l) := by
  cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

variable {l : Layer} {s u : MachineState} {d : Nat}

theorem select_run (pc : s.pc = markPC l + 24) (digit : s.getReg .x9 = BitVec.ofNat 64 d)
    (hd : d < chains l) :
    ∃ u, Steps Signer.image s 2 2 u ∧ u.pc = (if d < plain l then hashPC l else foldPC l) ∧
      RegsPreserved [.x20] s u ∧ ∀ a, u.getMem a = s.getMem a := by
  let t := (sel l).st.toState s ((sel l).pc.eval s + (markPC l + 24 - 4096))
  have r : Steps Signer.image s 2 2 t := by
    have sub := CodeAt.sub (stores_at l) 6 2 (by cases l <;> decide)
    cases l with
    | ht0 | ht2 => exact symRun_reloc sel0 rfl sub s pc trivial
    | ht1 => exact symRun_reloc sel1 rfl sub s pc trivial
  refine ⟨t,r,?_,SymState.regsPreserved (st := (sel l).st)
    (by cases l <;> rfl) s _,by cases l <;> exact fun _ => rfl⟩
  have branch : t.pc =
      (if ((if (s.getReg .x9).ult (BitVec.ofNat 64 (plain l)) then 1#64 else 0#64) != 0#64)
        then (if layer l = 1 then 4324#64 else 4304#64) else 4104#64) +
      (markPC l + 24 - 4096) := by cases l <;> rfl
  have hp : plain l ≤ 13 := by cases l <;> decide
  unfold chains at hd
  rw [branch,digit]
  simp only [BitVec.ult,decide_eq_true_eq,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show d < 2^64 by omega),Nat.mod_eq_of_lt (show plain l < 2^64 by omega)]
  by_cases h : d < plain l
  · rw [if_pos h,if_pos h]
    cases l <;> rfl
  · rw [if_neg h,if_neg h]
    cases l <;> rfl

private theorem header_run (pc : s.pc = hashPC l) (ports : Ports s) :
    ∃ u, Steps Signer.image s 7 7 u ∧ u.pc = hashPC l + 28 ∧
      fetch Signer.image u = some (.base .ECALL) ∧ Ports u ∧ hashArgumentsValid u = true ∧
      hashInput u = mkQuery 1 le_rfl (LeafMark.packet s) ∧ RegsPreserved [.x15,.x20] s u ∧
      ∀ a : Word, a.toNat < 0x2000 ∨ 0x2020 ≤ a.toNat ∨ a.toNat = 0x2008 → u.getMem a = s.getMem a := by
  have hc : CodeAt Signer.image (hashPC l) LeafMark.headerCode := by
    have sub := CodeAt.sub (hash_at l) 0 7 (by cases l <;> decide)
    rw [BitVec.add_zero] at sub
    exact sub
  have ok : LeafMark.pack.res.obligs s := by
    simp only [Result.obligs,LeafMark.pack.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ports.input]
    decide
  let u := LeafMark.pack.res.st.toState s (LeafMark.pack.res.pc.eval s + (hashPC l - 4096))
  have r : Steps Signer.image s 7 7 u := symRun_reloc LeafMark.pack rfl hc s pc ok
  have here : u.pc = hashPC l + 28 := bv_reloc_eq _ _ _ rfl
  have p : Ports u := ⟨ports.mode,ports.input,ports.len,ports.output,ports.radix⟩
  have mem (a : Word) : u.getMem a =
      if a = s.getReg .x10 + 24 then s.getReg .x14 else
      if a = s.getReg .x10 + 16 then s.getReg .x13 else
      if a = s.getReg .x10 + 0 then LeafMark.packet s 0 else s.getMem a := rfl
  rw [ports.input] at mem
  refine ⟨u,r,here,(CodeAt.fetch_at (hash_at l) 7 _ rfl u here).trans decode_ecall,p,?_,?_,
    SymState.regsPreserved (st := LeafMark.pack.res.st) rfl s _,?_⟩
  · rw [hashArgumentsValid,p.input,p.len,p.output]
    decide
  · apply hashInput_eq_mkQuery u 0x2000 1 le_rfl (LeafMark.packet s) p.input p.len (by decide) (by decide)
    intro j hj
    rw [mem]
    interval_cases j <;> rfl
  · intro a ha
    rw [mem,if_neg (by rintro rfl; revert ha; decide),if_neg (by rintro rfl; revert ha; decide),
      if_neg (by rintro rfl; revert ha; decide)]

private theorem answer_run (pc : u.pc = hashPC l + 28) (ports : Ports u) (a : BitVec 256) :
    ∃ v, Steps Signer.image (writeHash u a) 11 14 v ∧ v.pc = markPC l ∧
      v.getReg .x29 = u.getReg .x29 + 1 ∧ LeafMark.live v (FoldRound.result a) ∧
      RegsPreserved scratch u v ∧
      ∀ w : Word, w.toNat < 0x2040 ∨ 0x2060 ≤ w.toNat → v.getMem w = u.getMem w := by
  let b := writeHash u a
  have next : b.pc = hashPC l + 32 := by
    change u.pc + 4 = _
    rw [pc,BitVec.add_assoc]
    rfl
  have dest : b.getReg .x12 = 0x2040 := ports.output
  have ok : (back l).obligs b := by
    cases l <;> simp only [back,Result.obligs,back0.res,back1.res,Oblig.all,
      Oblig.holds,Addr.eval,E.eval,dest] <;> decide
  let v := (back l).st.toState b ((back l).pc.eval b + (hashPC l + 32 - 4096))
  have r : Steps Signer.image b 11 14 v := by
    have sub := CodeAt.sub (hash_at l) 8 11 (by cases l <;> decide)
    cases l with
    | ht0 | ht2 => exact symRun_reloc back0 rfl sub b next ok
    | ht1 => exact symRun_reloc back1 rfl sub b next ok
  have answer : b.getMem (b.getReg .x12) = a.extractLsb' 0 64 ∧
      b.getMem (b.getReg .x12 + 8) = a.extractLsb' 64 64 ∧
      b.getMem (b.getReg .x12 + 16) = a.extractLsb' 128 64 := by
    rw [dest]
    unfold b writeHash
    rw [ports.output]
    exact ⟨rfl,rfl,rfl⟩
  refine ⟨v,r,by cases l <;> rfl,by cases l <;> rfl,?_,?_,?_⟩
  · let q := rv64_remu (b.getMem (b.getReg .x12 + 16)) (b.getReg .x26)
    have repr : FoldRound.Represents (b.getMem (b.getReg .x12))
        ((((b.getMem (b.getReg .x12 + 8)) <<< (7 : Nat)) >>> (7 : Nat)) ||| (q <<< (57 : Nat)))
        (q >>> (7 : Nat)) (FoldRound.result a) := by
      unfold q
      rw [answer.1,answer.2.1,answer.2.2,show b.getReg .x26 = 131 from ports.radix]
      exact FoldRound.result_rep a
    cases l <;> exact repr
  · have keep : RegsPreserved scratch b v :=
      SymState.regsPreserved (st := (back l).st) (by cases l <;> decide) b _
    intro x hx
    exact (keep x hx).trans (by cases x <;> rfl)
  · intro w hw
    have noStore : v.getMem w = b.getMem w := by cases l <;> rfl
    rw [noStore]
    unfold b writeHash
    rw [MachineState.getMem_setPC,ports.output]
    simp only [MachineState.writeWords]
    repeat' rw [MachineState.getMem_setMem_ne]
    all_goals rintro rfl; revert hw; decide

def awayPacket (p : Word) := p.toNat < 0x2000 ∨ 0x2060 ≤ p.toNat ∨ p.toNat = 0x2008

theorem hash_run (h : Hash) (pc : s.pc = hashPC l) (ports : Ports s) :
    ∃ v, Exact h s v 19 151 1 ∧ v.pc = markPC l ∧
      v.getReg .x29 = s.getReg .x29 + 1 ∧
      LeafMark.live v (FoldRound.result (h (mkQuery 1 le_rfl (LeafMark.packet s)))) ∧
      RegsPreserved scratch s v ∧ ∀ w, awayPacket w → v.getMem w = s.getMem w := by
  obtain ⟨u,r,upc,op,p,valid,query,regs,mem⟩ := header_run pc ports
  obtain ⟨v,q,vpc,step,repr,keep,frame⟩ := answer_run upc p (h (hashInput u))
  have call : Exact h u (writeHash u (h (hashInput u))) 1 130 1 := by
    have blocks : (hashInput u).blocks = 1 := by rw [query,mkQuery_blocks]
    exact .hash op p.mode valid blocks
  rw [query] at repr
  refine ⟨v,Exact.trans (Exact.trans (Exact.steps r) call)
    (Exact.steps q),vpc,step.trans (by rw [regs _ (by decide)]),repr,
    regs.trans keep (by decide) (fun _ h => h),?_⟩
  intro w hw
  unfold awayPacket at hw
  exact (frame _ (by omega)).trans (mem _ (by omega))

#print axioms select_run
#print axioms hash_run
end Alias29.U2752.LowerLeaf
