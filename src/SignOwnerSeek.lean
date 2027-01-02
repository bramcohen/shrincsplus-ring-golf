import TopSeekRows
import TopSeekPartner

/-! The signer installs three owner trees. Their four jumps to full and
matched differ from HT3 because their tip implementation is shorter.
The shared blocks use TopSeek's checked slices verbatim. -/
namespace Alias29.U2752.OwnerSeek
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1600000

inductive Site : Word → Prop
  | four : Site 0x7798
  | five : Site 0x7f7c
  | six : Site 0x87e0

variable {base : Word} {i n : Nat} {r : Result} {s : MachineState}

theorem Site.code (site : Site base) : CodeAt Signer.image base ownerCode := by
  cases site <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem Site.shared (site : Site base) : Shared Signer.image base := Or.inr (Or.inl site.code)

def slice (i n : Nat) := (ownerCode.drop i).take n

abbrev room.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.ld (.reg .x4))
  let e1 : E := (.un (.ld .wu 4) e0)
  let e2 : E := (.bin .add (.reg .x4) (.c 8#64))
  let e3 : E := (.ld e2)
  let e4 : E := (.un (.ld .wu 0) e3)
  ⟨⟨{ RegFile.init with r8 := e1, r9 := e4 }, [], [.valid ⟨(some (.reg .x4)), 8#64⟩ 4, .align8 (.reg .x4), .valid ⟨(some (.reg .x4)), 4#64⟩ 4]⟩, (.ite .geu e1 e4 (.c 0x1254#64) (.c 0x100c#64)), .branch, 3, 3⟩
theorem room : (symRun {} (slice 1 3) 0x1000 3) = some room.res := by rfl
abbrev left.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r17 := (.reg .x20), r18 := (.bin .add (.reg .x16) (.c 0xffffffffffffffe0#64)) }, [], []⟩, (.c 0x10b4#64), .jump, 3, 3⟩
theorem left : (symRun {} (slice 45 3) 0x1000 3) = some left.res := by rfl
abbrev right.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r17 := (.bin .add (.reg .x16) (.c 0xffffffffffffffe0#64)), r18 := (.reg .x20) }, [], []⟩, (.c 0x10a8#64), .jump, 3, 3⟩
theorem right : (symRun {} (slice 48 3) 0x1000 3) = some right.res := by rfl
abbrev lengths.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.ld (.reg .x8))
  let e1 : E := (.un (.ld .wu 0) e0)
  let e2 : E := (.bin .add (.reg .x8) (.c 40#64))
  let e3 : E := (.ld e2)
  let e4 : E := (.un (.ld .wu 4) e3)
  let e5 : E := (.bin .sub e4 e1)
  let e6 : E := (.bin .add (.reg .x9) (.c 40#64))
  let e7 : E := (.ld e6)
  let e8 : E := (.un (.ld .wu 4) e7)
  let e9 : E := (.bin .add e5 e8)
  let e10 : E := (.ld (.reg .x9))
  let e11 : E := (.un (.ld .wu 0) e10)
  let e12 : E := (.bin .sub e9 e11)
  let e13 : E := (.bin .srl e12 (.c 5#64))
  ⟨⟨{ RegFile.init with r16 := e1, r20 := e13, r21 := e11 }, [], [.valid ⟨(some (.reg .x9)), 0#64⟩ 4, .align8 (.reg .x9), .valid ⟨(some (.reg .x9)), 44#64⟩ 4, .valid ⟨(some (.reg .x8)), 44#64⟩ 4, .align8 (.reg .x8), .valid ⟨(some (.reg .x8)), 0#64⟩ 4]⟩, (.ite .geu (.reg .x13) e13 (.c 0x117c#64) (.c 0x1024#64)), .branch, 9, 9⟩
theorem lengths : (symRun {} (slice 55 9) 0x1000 9) = some lengths.res := by rfl

private theorem Site.run (site : Site base)
    (run : symRun {} (slice i n) 0x1000 n = some r)
    (indep : allPcIndep (slice i n) = true) (bound : i+n ≤ 65)
    (pc : s.pc = loc base i) (valid : r.obligs s) :
    Steps Signer.image s r.steps r.cycles (out base i r s) :=
  symRun_reloc run indep (CodeAt.sub site.code i n bound) s pc valid

def seekPC (s : MachineState) :=
  if root s then 6 else if full s then 150 else if tip s then 65 else 6

/-- The nonroot capacity branch targets the owner full handler at
index 150. Join, tip, register preservation and costs are unchanged. -/
theorem Site.seek (site : Site base) (pc : s.pc = base) (span : Span (s.getReg .x4) 64) :
    ∃ t, Steps Signer.image s (seekCost s) (seekCost s) t ∧ t.pc = loc base (seekPC s) ∧
      t.getReg .x4 = s.getReg .x4 ∧ Kept s t := by
  let a := out base 0 rootTest.res s
  have first : Steps Signer.image s 1 1 a := site.shared.segment rootTest rfl (by decide) rfl
    (by rw [loc,Nat.mul_zero,BitVec.add_zero]; exact pc) trivial
  have ap : a.pc = loc base (if root s then 6 else 1) :=
    branch 0x1018 0x1004 rfl (by decide) (by decide)
  have ka : Kept s a := kept rfl rfl
  by_cases hr : root s = true
  · simp only [seekCost,seekPC,hr,if_true] at ap ⊢
    exact ⟨a,first,ap,rfl,ka⟩
  simp only [seekCost,seekPC,if_neg hr] at ap ⊢
  let b := out base 1 room.res a
  have second : Steps Signer.image a 3 3 b := site.run room rfl (by decide) ap (by
    simp only [Result.obligs,room.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
    exact ⟨span.load 8 (by decide) (by decide),span.1,span.load 4 (by decide) (by decide)⟩)
  have bp : b.pc = loc base (if full s then 150 else 4) :=
    branch 0x1254 0x100c (by
      simp only [room.res,E.eval,CmpOp.eval,UnOp.eval,LoadKind.fromWord,
        full,field,word,show alignToDword (BitVec.ofNat 64 4) = 0#64 from rfl,BitVec.add_zero]
      rfl) (by decide) (by decide)
  have kb : Kept s b := ka.trans (kept rfl rfl)
  by_cases hf : full s = true
  · rw [if_pos hf] at bp
    rw [if_pos hf,if_pos hf]
    exact ⟨b,first.trans second,bp,rfl,kb⟩
  rw [if_neg hf] at bp
  rw [if_neg hf,if_neg hf]
  have third := site.shared.segment tipTest rfl (by decide) rfl bp (by
    simp only [Result.obligs,tipTest.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
    exact ⟨span.1,span.load 16 (by decide) (by decide)⟩)
  exact ⟨_,(first.trans second).trans third,branch 0x10f4 0x1008 rfl (by decide) (by decide),
    rfl,kb.trans (kept rfl rfl)⟩

theorem Site.batch_draw (site : Site base) (pc : s.pc = loc base 55)
    (p : Span (s.getReg .x8) 64) (d : Span (s.getReg .x9) 64) :
    let k := if done s then 9 else 10
    ∃ t, Steps Signer.image s k k t ∧ t.pc = loc base (if done s then 150 else 24) ∧
      Row s t ∧ t.getReg .x16 = startAt s .x8 ∧ t.getReg .x20 = total s := by
  let a := out base 55 lengths.res s
  have run : Steps Signer.image s 9 9 a := site.run lengths rfl (by decide) pc (by
    simp only [Result.obligs,lengths.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
    exact ⟨d.load 0 (by decide) (by decide),d.1,d.load 44 (by decide) (by decide),
      p.load 44 (by decide) (by decide),p.1,p.load 0 (by decide) (by decide)⟩)
  have ap : a.pc = loc base (if done s then 150 else 64) :=
    branch 0x117c 0x1024 rfl (by decide) (by decide)
  have keep : Kept s a := kept rfl rfl
  split <;> rename_i h
  · rw [if_pos h] at ap
    exact ⟨_,run,ap,⟨keep,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
  · rw [if_neg h] at ap
    have jump := site.shared.segment back rfl (by decide) rfl ap trivial
    exact ⟨_,run.trans jump,dest (x := 0xf60) rfl (by decide),
      ⟨keep.trans (kept rfl rfl),rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

theorem Site.matched (site : Site base) : Matched Signer.image base 90 := by
  intro s pc valid
  let a := out base 43 putCursor.res s
  have run : Steps Signer.image s 2 2 a := site.shared.segment putCursor rfl (by decide) rfl pc (by
    simp only [Result.obligs,putCursor.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
    exact ⟨valid.1,valid.load 28 (by decide) (by decide)⟩)
  have ap : a.pc = loc base (if s.getReg .x14 != 0 then 48 else 45) :=
    branch 0x1014 0x1008 rfl (by decide) (by decide)
  have mem (p : Word) : a.getMem p =
      if p = stateAddr s then savedWord s else s.getMem p := rfl
  have front : RegsPreserved scratch s a :=
    SymState.regsPreserved (st := putCursor.res.st) (by decide) s _
  have store (t : MachineState) (k : Kept a t) (frame : t.getReg .x4 = s.getReg .x4) :
      Write s t (savedWord s) := by
    have m (p : Word) : t.getMem p = a.getMem p := congrFun k.mem p
    exact ⟨front.trans k.regs (fun _ h => h) (fun _ h => h),frame,
      (m _).trans ((mem _).trans (if_pos rfl)),fun p h => (m p).trans ((mem p).trans (if_neg h))⟩
  have minus : s.getReg .x16 + 18446744073709551584#64 = s.getReg .x16 - 32 := by
    rw [BitVec.sub_eq_add_neg]; rfl
  by_cases side : (s.getReg .x14 != 0) = true
  · rw [if_pos side] at ap
    rw [if_pos side,if_pos side]
    have choice := site.run right rfl (by decide) ap trivial
    exact ⟨_,run.trans choice,dest (x := 0x10a8) rfl (by decide),
      store _ (kept rfl rfl) rfl,minus,rfl⟩
  · rw [if_neg side] at ap
    rw [if_neg side,if_neg side]
    have choice := site.run left rfl (by decide) ap trivial
    exact ⟨_,run.trans choice,dest (x := 0x10b4) rfl (by decide),
      store _ (kept rfl rfl) rfl,rfl,minus⟩

/-- Partner scan from the current cursor. The first equal label wins.
The same cost bound covers an empty or exhausted row. -/
theorem Site.partners (site : Site base) (pc : s.pc = loc base 39)
    (frame : Span (s.getReg .x4) 64) (n : Nat) (space : Span (s.getReg .x16) (32*n))
    (endOfRow : (s.getReg .x22).toNat = (s.getReg .x16).toNat + 32*n) :
    ∃ t k, Steps Signer.image s k k t ∧ k ≤ 4*n+5 ∧
      ((Skipped s n ∧ t.pc = base ∧ Write s t (incWord s)) ∨
       ∃ i < n, Skipped s i ∧ s.getReg .x21 = label s (slot s i) ∧ t.pc = loc base 90 ∧
         Write s t (replaceWord32 (s.getMem (stateAddr s)) 1 ((slot s i + 32).truncate 32)) ∧
         t.getReg .x17 = (if s.getReg .x14 != 0 then slot s i else s.getReg .x20) ∧
         t.getReg .x18 = (if s.getReg .x14 != 0 then s.getReg .x20 else slot s i)) :=
  site.shared.partners site.matched pc frame n space endOfRow

/-- A root with no pending cursor descends to the first left child.
The frame addresses here are the signer's owner heap addresses. -/
theorem Site.initial_root (site : Site base) (pc : s.pc = base)
    (ptr : s.getReg .x4 = 0x101040) (ref : s.getReg .x6 = 0x101040)
    (mode : s.getReg .x7 = 0) (left : s.getWord32 (0x101040 + 16) = 0x101080)
    (step : s.getWord32 (0x101040 + 24) = 0) (cur : s.getWord32 (0x101040 + 28) = 0) :
    ∃ t, Steps Signer.image s 13 13 t ∧ t.pc = base ∧ t.getReg .x4 = 0x101080 ∧ Kept s t :=
  site.shared.initial_root pc ptr ref mode (by unfold Span; decide) left step cur

#print axioms Site.code
#print axioms Site.seek
#print axioms Site.batch_draw
#print axioms Site.matched
#print axioms Site.partners
#print axioms Site.initial_root
end Alias29.U2752.OwnerSeek
