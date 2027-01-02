import TopSeekRows
import TopSeekPartner

/-! Signer HT0 has the HT3 seek code. HT1 and HT2 use the same
longer tip, moving full and matched by sixteen words. -/
namespace Alias29.U2752.LowerSeek
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

inductive Site : Word → Prop
  | ht0 : Site 0x3954
  | ht1 : Site 0x4428
  | ht2 : Site 0x4f2c

variable {base : Word} {s t : MachineState} {i n : Nat} {r : Result}

theorem ht0_at : CodeAt Signer.image 0x3954 code :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem Site.either (site : Site base) :
    base = 0x3954 ∨ base ≠ 0x3954 ∧ CodeAt Signer.image base middleCode := by
  cases site
  · exact .inl rfl
  all_goals exact .inr ⟨by decide,CodeAt.of_take (by decide) (by decide) (by decide) rfl⟩

theorem Site.shared (site : Site base) : Shared Signer.image base := by
  rcases site.either with rfl | ⟨_,mid⟩
  · exact Or.inl ht0_at
  · exact Or.inr (.inr mid)

def fullIndex (base : Word) := if base = 0x3954 then 159 else 175
def matchedIndex (base : Word) := if base = 0x3954 then 99 else 115
def seekPC (base : Word) (s : MachineState) :=
  if root s then 6 else if full s then fullIndex base else if tip s then 65 else 6

def slice (i n : Nat) := (middleCode.drop i).take n
abbrev room.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.ld (.reg .x4))
  let e1 : E := (.un (.ld .wu 4) e0)
  let e2 : E := (.bin .add (.reg .x4) (.c 8#64))
  let e3 : E := (.ld e2)
  let e4 : E := (.un (.ld .wu 0) e3)
  ⟨⟨{ RegFile.init with r8 := e1, r9 := e4 }, [], [.valid ⟨(some (.reg .x4)), 8#64⟩ 4, .align8 (.reg .x4), .valid ⟨(some (.reg .x4)), 4#64⟩ 4]⟩, (.ite .geu e1 e4 (.c 0x12b8#64) (.c 0x100c#64)), .branch, 3, 3⟩
theorem room : (symRun {} (slice 1 3) 0x1000 3) = some room.res := by rfl
abbrev left.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r17 := (.reg .x20), r18 := (.bin .add (.reg .x16) (.c 0xffffffffffffffe0#64)) }, [], []⟩, (.c 0x1118#64), .jump, 3, 3⟩
theorem left : (symRun {} (slice 45 3) 0x1000 3) = some left.res := by rfl
abbrev right.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨{ RegFile.init with r17 := (.bin .add (.reg .x16) (.c 0xffffffffffffffe0#64)), r18 := (.reg .x20) }, [], []⟩, (.c 0x110c#64), .jump, 3, 3⟩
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
  ⟨⟨{ RegFile.init with r16 := e1, r20 := e13, r21 := e11 }, [], [.valid ⟨(some (.reg .x9)), 0#64⟩ 4, .align8 (.reg .x9), .valid ⟨(some (.reg .x9)), 44#64⟩ 4, .valid ⟨(some (.reg .x8)), 44#64⟩ 4, .align8 (.reg .x8), .valid ⟨(some (.reg .x8)), 0#64⟩ 4]⟩, (.ite .geu (.reg .x13) e13 (.c 0x11e0#64) (.c 0x1024#64)), .branch, 9, 9⟩
theorem lengths : (symRun {} (slice 55 9) 0x1000 9) = some lengths.res := by rfl

private theorem run (mid : CodeAt Signer.image base middleCode)
    (exec : symRun {} (slice i n) 0x1000 n = some r)
    (indep : allPcIndep (slice i n) = true) (bound : i+n ≤ 65)
    (pc : s.pc = loc base i) (valid : r.obligs s) :
    Steps Signer.image s r.steps r.cycles (out base i r s) :=
  symRun_reloc exec indep (CodeAt.sub mid i n bound) s pc valid

theorem Site.seek (site : Site base) (pc : s.pc = base) (span : Span (s.getReg .x4) 64) :
    ∃ t, Steps Signer.image s (seekCost s) (seekCost s) t ∧ t.pc = loc base (seekPC base s) ∧
      t.getReg .x4 = s.getReg .x4 ∧ Kept s t := by
  rcases site.either with rfl | ⟨ne,mid⟩
  · exact TopSeek.seek ht0_at pc span
  let a := out base 0 rootTest.res s
  have start : Steps Signer.image s 1 1 a := site.shared.segment rootTest rfl (by decide) rfl
    (by rw [loc,Nat.mul_zero,BitVec.add_zero]; exact pc) trivial
  have ap : a.pc = loc base (if root s then 6 else 1) :=
    branch 0x1018 0x1004 rfl (by decide) (by decide)
  have ka : Kept s a := kept rfl rfl
  by_cases hr : root s = true
  · simp only [seekCost,seekPC,hr,if_true] at ap ⊢
    exact ⟨a,start,ap,rfl,ka⟩
  simp only [seekCost,seekPC,if_neg hr,fullIndex,if_neg ne] at ap ⊢
  let b := out base 1 room.res a
  have test : Steps Signer.image a 3 3 b := run mid room rfl (by decide) ap (by
    simp only [Result.obligs,room.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
    exact ⟨span.load 8 (by decide) (by decide),span.1,span.load 4 (by decide) (by decide)⟩)
  have bp : b.pc = loc base (if full s then 175 else 4) :=
    branch 0x12b8 0x100c (by
      simp only [room.res,E.eval,CmpOp.eval,UnOp.eval,LoadKind.fromWord,
        full,field,word,show alignToDword (BitVec.ofNat 64 4) = 0#64 from rfl,BitVec.add_zero]
      rfl) (by decide) (by decide)
  have kb : Kept s b := ka.trans (kept rfl rfl)
  by_cases hf : full s = true
  · rw [if_pos hf] at bp
    rw [if_pos hf,if_pos hf]
    exact ⟨b,start.trans test,bp,rfl,kb⟩
  rw [if_neg hf] at bp
  rw [if_neg hf,if_neg hf]
  have last := site.shared.segment tipTest rfl (by decide) rfl bp (by
    simp only [Result.obligs,tipTest.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
    exact ⟨span.1,span.load 16 (by decide) (by decide)⟩)
  exact ⟨_,(start.trans test).trans last,branch 0x10f4 0x1008 rfl (by decide) (by decide),
    rfl,kb.trans (kept rfl rfl)⟩

theorem Site.batch_draw (site : Site base) (pc : s.pc = loc base 55)
    (p : Span (s.getReg .x8) 64) (d : Span (s.getReg .x9) 64) :
    let k := if done s then 9 else 10
    ∃ t, Steps Signer.image s k k t ∧ t.pc = loc base (if done s then fullIndex base else 24) ∧
      Row s t ∧ t.getReg .x16 = startAt s .x8 ∧ t.getReg .x20 = total s := by
  rcases site.either with rfl | ⟨ne,mid⟩
  · exact TopSeek.batch_draw ht0_at pc p d
  rw [fullIndex,if_neg ne]
  let a := out base 55 lengths.res s
  have test : Steps Signer.image s 9 9 a := run mid lengths rfl (by decide) pc (by
    simp only [Result.obligs,lengths.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
    exact ⟨d.load 0 (by decide) (by decide),d.1,d.load 44 (by decide) (by decide),
      p.load 44 (by decide) (by decide),p.1,p.load 0 (by decide) (by decide)⟩)
  have ap : a.pc = loc base (if done s then 175 else 64) :=
    branch 0x11e0 0x1024 rfl (by decide) (by decide)
  have keep : Kept s a := kept rfl rfl
  split <;> rename_i h
  · rw [if_pos h] at ap
    exact ⟨_,test,ap,⟨keep,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
  · rw [if_neg h] at ap
    have jump := site.shared.segment back rfl (by decide) rfl ap trivial
    exact ⟨_,test.trans jump,dest (x := 0xf60) rfl (by decide),
      ⟨keep.trans (kept rfl rfl),rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

theorem Site.matched (site : Site base) : Matched Signer.image base (matchedIndex base) := by
  rcases site.either with rfl | ⟨ne,mid⟩
  · intro s pc valid
    exact TopSeek.matched ht0_at pc valid
  rw [matchedIndex,if_neg ne]
  intro s pc valid
  let a := out base 43 putCursor.res s
  have saved : Steps Signer.image s 2 2 a := site.shared.segment putCursor rfl (by decide) rfl pc (by
    simp only [Result.obligs,putCursor.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
    exact ⟨valid.1,valid.load 28 (by decide) (by decide)⟩)
  have ap : a.pc = loc base (if s.getReg .x14 != 0 then 48 else 45) :=
    branch 0x1014 0x1008 rfl (by decide) (by decide)
  have update : Write s a (savedWord s) := by
    have mem (p : Word) : a.getMem p =
        if p = stateAddr s then savedWord s else s.getMem p := rfl
    exact ⟨SymState.regsPreserved (st := putCursor.res.st) (by decide) s _,rfl,
      (mem _).trans (if_pos rfl),fun p h => (mem p).trans (if_neg h)⟩
  have carry (t : MachineState) (k : Kept a t) (frame : t.getReg .x4 = s.getReg .x4) :
      Write s t (savedWord s) :=
    ⟨update.regs.trans k.regs (fun _ h => h) (fun _ h => h),frame,
      (congrFun k.mem _).trans update.stored,fun p h => (congrFun k.mem p).trans (update.keep p h)⟩
  have minus : s.getReg .x16 + 18446744073709551584#64 = s.getReg .x16 - 32 := by
    rw [BitVec.sub_eq_add_neg]; rfl
  by_cases side : (s.getReg .x14 != 0) = true
  · rw [if_pos side] at ap
    rw [if_pos side,if_pos side]
    have choice := run mid right rfl (by decide) ap trivial
    exact ⟨_,saved.trans choice,dest (x := 0x110c) rfl (by decide),
      carry _ (kept rfl rfl) rfl,minus,rfl⟩
  · rw [if_neg side] at ap
    rw [if_neg side,if_neg side]
    have choice := run mid left rfl (by decide) ap trivial
    exact ⟨_,saved.trans choice,dest (x := 0x1118) rfl (by decide),
      carry _ (kept rfl rfl) rfl,rfl,minus⟩

theorem Site.initial_root (site : Site base) (pc : s.pc = base)
    (ptr : s.getReg .x4 = 0x92040) (ref : s.getReg .x6 = 0x92040)
    (mode : s.getReg .x7 = 0) (left : s.getWord32 (0x92040 + 16) = 0x92080)
    (step : s.getWord32 (0x92040 + 24) = 0) (cur : s.getWord32 (0x92040 + 28) = 0) :
    ∃ t, Steps Signer.image s 13 13 t ∧ t.pc = base ∧ t.getReg .x4 = 0x92080 ∧ Kept s t :=
  site.shared.initial_root pc ptr ref mode (by unfold Span; decide) left step cur

/-- Memory disjoint from the installed HT frames includes coordinates,
the saved reveal cursor and the division tables. -/
structure Control (s t : MachineState) : Prop where
  state : t.getReg .x2 = s.getReg .x2
  mem : ∀ p : Word, p.toNat < 0x92000 ∨ 0xb2000 ≤ p.toNat → t.getMem p = s.getMem p

theorem control_of_write {x : Word} (w : Write s t x)
    (lo : 0x92000 ≤ (s.getReg .x4).toNat) (hi : (s.getReg .x4).toNat + 64 ≤ 0xb2000) :
    Control s t := by
  refine ⟨w.regs _ (by decide),?_⟩
  intro p h
  apply w.keep
  rintro rfl
  rw [stateAddr,BitVec.toNat_add,show (24 : Word).toNat = 24 from rfl,
    Nat.mod_eq_of_lt (by omega)] at h
  omega

/-- Lower tree entries occupy 32 bytes, with at least the first 24
available for a subsequent path read. -/
def Entry (p : Word) := 0x80000 ≤ p.toNat ∧ p.toNat + 24 ≤ 2^24 ∧ p.toNat % 8 = 0

theorem Site.partners (site : Site base) (pc : s.pc = loc base 39)
    (lo : 0x92000 ≤ (s.getReg .x4).toNat) (hi : (s.getReg .x4).toNat + 64 ≤ 0xb2000)
    (aligned : (s.getReg .x4).toNat % 8 = 0)
    (draw : Entry (s.getReg .x20)) (start : 0x80000 ≤ (s.getReg .x16).toNat)
    (n : Nat) (space : Span (s.getReg .x16) (32*n))
    (endOfRow : (s.getReg .x22).toNat = (s.getReg .x16).toNat + 32*n) :
    ∃ t k, Steps Signer.image s k k t ∧ k ≤ 4*n+5 ∧ Control s t ∧
      ((Skipped s n ∧ t.pc = base ∧ Write s t (incWord s)) ∨
       ∃ i < n, Skipped s i ∧ s.getReg .x21 = label s (slot s i) ∧
         t.pc = loc base (matchedIndex base) ∧
         Write s t (replaceWord32 (s.getMem (stateAddr s)) 1 ((slot s i + 32).truncate 32)) ∧
         t.getReg .x17 = (if s.getReg .x14 != 0 then slot s i else s.getReg .x20) ∧
         t.getReg .x18 = (if s.getReg .x14 != 0 then s.getReg .x20 else slot s i) ∧
         Entry (t.getReg .x17) ∧ Entry (t.getReg .x18)) := by
  have frame : Span (s.getReg .x4) 64 := ⟨aligned,by unfold MEMORY_BYTES; omega⟩
  obtain ⟨t,k,path,bound,(miss|hit)⟩ := site.shared.partners site.matched pc frame n space endOfRow
  · exact ⟨t,k,path,bound,control_of_write miss.2.2 lo hi,.inl miss⟩
  obtain ⟨i,small,no,eq,atMatch,w,x,y⟩ := hit
  have entry : Entry (slot s i) := by
    obtain ⟨al,lim⟩ := space
    unfold MEMORY_BYTES at lim
    unfold Entry slot
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : 32*i < 2^64),
      Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨t,k,path,bound,control_of_write w lo hi,.inr ⟨i,small,no,eq,atMatch,w,x,y,?_⟩⟩
  rw [x,y]
  split
  · exact ⟨entry,draw⟩
  · exact ⟨draw,entry⟩

#print axioms ht0_at
#print axioms Site.shared
#print axioms Site.seek
#print axioms Site.batch_draw
#print axioms Site.matched
#print axioms Site.initial_root
#print axioms Site.partners
end Alias29.U2752.LowerSeek
