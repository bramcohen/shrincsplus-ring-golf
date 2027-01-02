import LowerLeafSetup

/-! Construction of the first PRF packet. The layer zero header fits a
single instruction, the other two layer headers each require two. -/

namespace Alias29.U2752.LowerLeaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
set_option autoImplicit false
set_option maxRecDepth 7200
set_option maxHeartbeats 1200000

private def prepCode (l : Layer) := ((code l).drop 17).take (setupLen l)
abbrev prep0.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r12 := (.c 0x4000#64), r20 := (.bin .or (.bin .sll (.reg .x6) (.c 16#64)) (.c 1#64)), r21 := (.c 0x10000000#64), r22 := (.bin .add (.reg .x7) (.c 1#64)) }, [(⟨(some (.reg .x10)), 56#64⟩, (.c 0#64)), (⟨(some (.reg .x10)), 48#64⟩, (.c 0#64)), (⟨(some (.reg .x10)), 40#64⟩, (.c 0#64)), (⟨(some (.reg .x10)), 32#64⟩, (.c 0#64)), (⟨(some (.reg .x10)), 24#64⟩, (.ld (.c 24#64))), (⟨(some (.reg .x10)), 16#64⟩, (.ld (.c 16#64)))], [.valid ⟨(some (.reg .x10)), 56#64⟩ 8, .valid ⟨(some (.reg .x10)), 48#64⟩ 8, .valid ⟨(some (.reg .x10)), 40#64⟩ 8, .valid ⟨(some (.reg .x10)), 32#64⟩ 8, .valid ⟨(some (.reg .x10)), 24#64⟩ 8, .ne ⟨none, 24#64⟩ ⟨(some (.reg .x10)), 16#64⟩, .valid ⟨(some (.reg .x10)), 16#64⟩ 8]⟩, (.c 0x1038#64), .fuel, 14, 14⟩
theorem prep0 : (symRun { noAlias := true } (prepCode .ht0) 4096#64 14) = some prep0.res := by rfl
abbrev prep1.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r12 := (.c 0x4000#64), r20 := (.bin .or (.bin .sll (.reg .x6) (.c 16#64)) (.c 0x1001#64)), r21 := (.c 0x10000000#64), r22 := (.bin .add (.reg .x7) (.c 1#64)) }, [(⟨(some (.reg .x10)), 56#64⟩, (.c 0#64)), (⟨(some (.reg .x10)), 48#64⟩, (.c 0#64)), (⟨(some (.reg .x10)), 40#64⟩, (.c 0#64)), (⟨(some (.reg .x10)), 32#64⟩, (.c 0#64)), (⟨(some (.reg .x10)), 24#64⟩, (.ld (.c 24#64))), (⟨(some (.reg .x10)), 16#64⟩, (.ld (.c 16#64)))], [.valid ⟨(some (.reg .x10)), 56#64⟩ 8, .valid ⟨(some (.reg .x10)), 48#64⟩ 8, .valid ⟨(some (.reg .x10)), 40#64⟩ 8, .valid ⟨(some (.reg .x10)), 32#64⟩ 8, .valid ⟨(some (.reg .x10)), 24#64⟩ 8, .ne ⟨none, 24#64⟩ ⟨(some (.reg .x10)), 16#64⟩, .valid ⟨(some (.reg .x10)), 16#64⟩ 8]⟩, (.c 0x103c#64), .fuel, 15, 15⟩
theorem prep1 : (symRun { noAlias := true } (prepCode .ht1) 4096#64 15) = some prep1.res := by rfl
abbrev prep2.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r12 := (.c 0x4000#64), r20 := (.bin .or (.bin .sll (.reg .x6) (.c 16#64)) (.c 0x2001#64)), r21 := (.c 0x10000000#64), r22 := (.bin .add (.reg .x7) (.c 1#64)) }, [(⟨(some (.reg .x10)), 56#64⟩, (.c 0#64)), (⟨(some (.reg .x10)), 48#64⟩, (.c 0#64)), (⟨(some (.reg .x10)), 40#64⟩, (.c 0#64)), (⟨(some (.reg .x10)), 32#64⟩, (.c 0#64)), (⟨(some (.reg .x10)), 24#64⟩, (.ld (.c 24#64))), (⟨(some (.reg .x10)), 16#64⟩, (.ld (.c 16#64)))], [.valid ⟨(some (.reg .x10)), 56#64⟩ 8, .valid ⟨(some (.reg .x10)), 48#64⟩ 8, .valid ⟨(some (.reg .x10)), 40#64⟩ 8, .valid ⟨(some (.reg .x10)), 32#64⟩ 8, .valid ⟨(some (.reg .x10)), 24#64⟩ 8, .ne ⟨none, 24#64⟩ ⟨(some (.reg .x10)), 16#64⟩, .valid ⟨(some (.reg .x10)), 16#64⟩ 8]⟩, (.c 0x103c#64), .fuel, 15, 15⟩
theorem prep2 : (symRun { noAlias := true } (prepCode .ht2) 4096#64 15) = some prep2.res := by rfl

private def prep : Layer → Result | .ht0 => prep0.res | .ht1 => prep1.res | .ht2 => prep2.res

structure Packet (s : MachineState) (seed : BitVec 128) (tree : Word) : Prop where
  index : s.getMem 0x2008 = tree
  lo : s.getMem 0x2010 = seed.extractLsb' 0 64
  hi : s.getMem 0x2018 = seed.extractLsb' 64 64
  pad₀ : s.getMem 0x2020 = 0
  pad₁ : s.getMem 0x2028 = 0
  pad₂ : s.getMem 0x2030 = 0
  pad₃ : s.getMem 0x2038 = 0

structure Calling (l : Layer) (s : MachineState) (seed : BitVec 128) (tree : Word)
    (g j r : Nat) : Prop where
  pc : s.pc = prf l
  zero : s.getReg .x5 = 0
  src : s.getReg .x10 = 0x2000
  bytes : s.getReg .x11 = 64
  out : s.getReg .x12 = TreeLeaf.dst j
  tag : s.getReg .x20 = header l g j
  delta : s.getReg .x21 = 0x10000000
  remaining : s.getReg .x22 = BitVec.ofNat 64 r
  packet : Packet s seed tree

structure Prepared (l : Layer) (s t : MachineState) (seed : BitVec 128) (tree : Word)
    (g : Nat) : Prop where
  call : Calling l t seed tree g 0 (calls l g)
  length : t.getReg .x7 = BitVec.ofNat 64 (size l g)
  position : t.getReg .x27 = 0
  regs : RegsPreserved TreeLeaf.setupClob s t
  mem : ∀ a : Word, (a.toNat < 0x2010 ∨ 0x2040 ≤ a.toNat) → t.getMem a = s.getMem a

variable {l : Layer} {s : MachineState} {seed : BitVec 128} {tree : Word} {g : Nat}

theorem setup_run (ready : Ready l s g tree) (hg : g < groups l) (sk : TreeLeaf.Seed s seed) :
    ∃ t, Steps Signer.image s (9+capped l g+setupLen l) (15+capped l g+setupLen l) t ∧
      Prepared l s t seed tree g := by
  obtain ⟨u,init,sz⟩ := group_run ready hg
  have src := (sz.regs .x10 (by decide)).trans ready.src
  have ok : (prep l).obligs u := by
    cases l <;>
      simp only [prep, Result.obligs, prep0.res, prep1.res, prep2.res, Oblig.all, Oblig.holds,
        Addr.eval, E.eval, src] <;> decide
  let v := (prep l).st.toState u ((prep l).pc.eval u + (base l + 68 - 4096))
  have run : Steps Signer.image u (setupLen l) (setupLen l) v := by
    have sub := CodeAt.sub (code_at l) 17 (setupLen l) (by cases l <;> decide)
    cases l with
    | ht0 => exact symRun_reloc prep0 rfl sub u sz.pc ok
    | ht1 => exact symRun_reloc prep1 rfl sub u sz.pc ok
    | ht2 => exact symRun_reloc prep2 rfl sub u sz.pc ok
  have regs : RegsPreserved [.x12,.x20,.x21,.x22] u v :=
    SymState.regsPreserved (st := (prep l).st) (by cases l <;> rfl) u _
  have allRegs : RegsPreserved TreeLeaf.setupClob s v := sz.regs.trans regs (by decide) (by decide)
  have mem (a : Word) : v.getMem a =
      if a = 0x2038 then 0 else if a = 0x2030 then 0 else
      if a = 0x2028 then 0 else if a = 0x2020 then 0 else
      if a = 0x2018 then s.getMem 24 else if a = 0x2010 then s.getMem 16 else s.getMem a := by
    cases l <;> simp only [v, prep, SymState.toState_getMem, prep0.res, prep1.res, prep2.res,
      memEval, Addr.eval, E.eval, src, sz.mem] <;> rfl
  refine ⟨v,init.trans run,⟨by cases l <;> rfl,
    (allRegs _ (by decide)).trans ready.zero, (regs _ (by decide)).trans src,
    (allRegs _ (by decide)).trans ready.bytes, by cases l <;> rfl, ?_, by cases l <;> rfl,
    ?_,?_⟩,(regs _ (by decide)).trans sz.length,(regs _ (by decide)).trans sz.position,
    allRegs,?_⟩
  · rw [show v.getReg .x20 = ((u.getReg .x6 <<< (16 : Nat)) |||
      BitVec.ofNat 64 (4096*layer l + 1)) by cases l <;> rfl, sz.index]
    exact (arithmetic l g hg).2.2.2.2
  · rw [show v.getReg .x22 = u.getReg .x7 + 1#64 by cases l <;> rfl,sz.length,bv_ofNat_add]
    rfl
  · constructor <;> rw [mem]
    all_goals first | exact ready.index | exact sk.lo | exact sk.hi | rfl
  · intro a ha
    rw [mem]
    split_ifs <;> first | rfl | subst a; exact absurd ha (by decide)

#print axioms setup_run

end Alias29.U2752.LowerLeaf
