import SignLogA5FirstOwner2752

/-! Reuse only words 0 through 17 of each seek block.
See SignLogA5FirstOwner2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.First
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores (atByte)
open Stores.Owner (Height framePtr OpenNode)
open Stores.Owner.Lazy (Parent tests source peer frame_nat frame_ne openAt)
open TopSeek
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {h : Height} {s : MachineState} {j n : ℕ} {p b : Word}

private theorem entryCode (d : Height) : CodeAt image (loc d.seek 0) (part 0 1) := by
  cases d <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

private theorem capacityCode (d : Height) : CodeAt image (loc d.seek 1) (OwnerSeek.slice 1 3) := by
  cases d <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

private theorem leafCode (d : Height) : CodeAt image (loc d.seek 4) (part 4 2) := by
  cases d <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

private theorem forkCode (d : Height) : CodeAt image (loc d.seek 6) (part 6 9) := by
  cases d <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

private theorem modeCode (d : Height) : CodeAt image (loc d.seek 15) (part 15 1) := by
  cases d <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

private theorem downCode (d : Height) : CodeAt image (loc d.seek 16) (part 16 2) := by
  cases d <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem seekRun (pc : s.pc = h.seek) (span : Span (s.getReg .x4) 64) :
    ∃ t, Steps image s (seekCost s) (seekCost s) t ∧ t.pc = loc h.seek (OwnerSeek.seekPC s) ∧
      t.getReg .x4 = s.getReg .x4 ∧ Kept s t := by
  let a := out h.seek 0 rootTest.res s
  have first : Steps image s 1 1 a := symRun_reloc rootTest rfl (entryCode h) s
    (by rw [loc,Nat.mul_zero,BitVec.add_zero]; exact pc) trivial
  have ap : a.pc = loc h.seek (if root s then 6 else 1) :=
    branch 0x1018 0x1004 rfl (by decide) (by decide)
  have ka : Kept s a := kept rfl rfl
  by_cases hr : root s = true
  · simp only [seekCost,OwnerSeek.seekPC,hr,if_true] at ap ⊢
    exact ⟨a,first,ap,rfl,ka⟩
  simp only [seekCost,OwnerSeek.seekPC,if_neg hr] at ap ⊢
  let b := out h.seek 1 OwnerSeek.room.res a
  have second : Steps image a 3 3 b := symRun_reloc OwnerSeek.room rfl (capacityCode h) a ap (by
    simp only [Result.obligs,OwnerSeek.room.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
    exact ⟨span.load 8 (by decide) (by decide),span.1,span.load 4 (by decide) (by decide)⟩)
  have bp : b.pc = loc h.seek (if full s then 150 else 4) :=
    branch 0x1254 0x100c (by
      simp only [OwnerSeek.room.res,E.eval,CmpOp.eval,UnOp.eval,LoadKind.fromWord,
        full,field,word,show alignToDword (BitVec.ofNat 64 4) = 0#64 from rfl,BitVec.add_zero]
      rfl) (by decide) (by decide)
  have kb : Kept s b := ka.trans (kept rfl rfl)
  by_cases hf : full s = true
  · rw [if_pos hf] at bp
    rw [if_pos hf,if_pos hf]
    exact ⟨b,first.trans second,bp,rfl,kb⟩
  rw [if_neg hf] at bp
  rw [if_neg hf,if_neg hf]
  have third := symRun_reloc tipTest rfl (leafCode h) b bp (by
    simp only [Result.obligs,tipTest.res,Oblig.all,Oblig.holds,Addr.eval,E.eval]
    exact ⟨span.1,span.load 16 (by decide) (by decide)⟩)
  exact ⟨_,(first.trans second).trans third,branch 0x10f4 0x1008 rfl (by decide) (by decide),
    rfl,kb.trans (kept rfl rfl)⟩

theorem joinRun (pc : s.pc = loc h.seek 6)
    (span : Span (s.getReg .x4) 64) :
    ∃ t, Steps image s (joinCost s) (joinCost s) t ∧ t.pc = loc h.seek (joinPC s) ∧
      Children s t := by
  let a := out h.seek 6 children.res s
  have run : Steps image s 9 9 a := symRun_reloc children rfl (forkCode h) s pc (by
    simp only [Result.obligs, children.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    exact ⟨span.load 28 (by decide) (by decide), span.load 16 (by decide) (by decide),
      span.1, span.load 24 (by decide) (by decide)⟩)
  have ap : a.pc = loc h.seek (if live s then 24 else 15) :=
    branch 0x1048 0x1024 rfl (by decide) (by decide)
  have keep : Kept s a := kept rfl rfl
  by_cases cur : live s = true
  · simp only [joinCost, joinPC, cur, if_true] at ap ⊢
    exact ⟨a, run, ap, keep, by rw [if_pos (by simp [cur])]; rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [joinCost, joinPC, cur] at ap ⊢
  let b := out h.seek 15 batchTest.res a
  have test : Steps image a 1 1 b := symRun_reloc batchTest rfl (modeCode h) a ap trivial
  have bp : b.pc = loc h.seek (if batch s then 55 else 16) :=
    branch 0x10a0 0x1004 rfl (by decide) (by decide)
  have preserve : Kept s b := keep.trans (kept rfl rfl)
  by_cases mode : batch s = true
  · simp only [mode, if_true] at bp ⊢
    exact ⟨b, run.trans test, bp, preserve, by rw [if_pos (by simp [mode])]; rfl,
      rfl, rfl, rfl, rfl, rfl⟩
  simp only [mode] at bp ⊢
  have child := symRun_reloc descend rfl (downCode h) b bp trivial
  refine ⟨_, (run.trans test).trans child, dest (x := 0xfc0) rfl (by decide),
    preserve.trans (kept rfl rfl), ?_, rfl, rfl, rfl, rfl, rfl⟩
  rw [if_neg (by simp [cur, mode])]
  rfl

theorem nodeTest (a : OpenNode s p b) (pc : s.pc = h.seek)
    (ptr : s.getReg .x4 = p) (span : Span p 64) (ref : s.getReg .x6 = 0x101040)
    (ne : p ≠ 0x101040) :
    ∃ t, Steps image s 6 6 t ∧ t.pc = loc h.seek (if b == 0 then 65 else 6) ∧
      t.getReg .x4 = p ∧ Kept s t := by
  obtain ⟨t,step,here,pos,keep⟩ := seekRun (h := h) pc (by rw [ptr]; exact span)
  have nr : root s = false := by rw [root,ptr,ref]; exact beq_eq_false_iff_ne.mpr ne
  have room : full s = false := by rw [full,field,field,ptr,a.room]; rfl
  have lf : TopSeek.tip s = (b == 0) := by rw [TopSeek.tip,field,ptr,a.left]
  simp only [seekCost,OwnerSeek.seekPC,nr,room,lf,Bool.false_eq_true,if_false] at step here
  exact ⟨_,step,here,pos.trans ptr,keep⟩

private theorem parentTest (a : Parent s j n) (pc : s.pc = h.seek)
    (ptr : s.getReg .x4 = framePtr j) (room : openAt s j) :
    ∃ t, Steps image s (tests j) (tests j) t ∧ t.pc = loc h.seek 6 ∧
      t.getReg .x4 = framePtr j ∧ Kept s t := by
  obtain ⟨t,run,next,pos,keep⟩ := seekRun (h := h) pc (by rw [ptr]; exact a.span)
  by_cases top : j = 1
  · have yes : TopSeek.root s = true := by rw [TopSeek.root,ptr,a.root,top]; rfl
    rw [seekCost,yes,if_pos rfl] at run
    rw [OwnerSeek.seekPC,yes,if_pos rfl] at next
    rw [tests,if_pos top]
    exact ⟨_,run,next,pos.trans ptr,keep⟩
  · have lo := a.low
    have hi := a.high
    have no : TopSeek.root s = false := by
      rw [TopSeek.root,ptr,a.root]
      exact beq_eq_false_iff_ne.mpr (frame_ne (by omega) (by omega))
    have valid : full s = false := by rw [full,field,field,ptr,room.resolve_left top]; rfl
    have inner : TopSeek.tip s = false := by
      rw [TopSeek.tip,field,ptr,a.left]
      apply beq_eq_false_iff_ne.mpr
      intro eq
      have size := frame_nat (j := 2*j) (by omega)
      rw [eq,show (0:Word).toNat = 0 from rfl] at size
      omega
    simp only [seekCost,OwnerSeek.seekPC,no,valid,inner,Bool.false_eq_true,if_false] at run next
    rw [tests,if_neg top]
    exact ⟨_,run,next,pos.trans ptr,keep⟩

theorem parentJoin (a : Parent s j n) (pc : s.pc = h.seek)
    (ptr : s.getReg .x4 = framePtr j) (room : openAt s j) :
    ∃ t, Steps image s (tests j + joinCost s) (tests j + joinCost s) t ∧
      t.pc = loc h.seek (joinPC s) ∧ Kept s t ∧
      t.getReg .x4 = (if TopSeek.live s then framePtr j else framePtr (source j n)) ∧
      t.getReg .x9 = framePtr (source j n) ∧ t.getReg .x8 = framePtr (peer j n) ∧
      t.getReg .x13 = atByte n ∧ t.getReg .x14 = atByte (n%2) ∧
      t.getReg .x16 = word s (framePtr j) 28 := by
  obtain ⟨u,run,next,pos,keep⟩ := parentTest (h := h) a pc ptr room
  obtain ⟨t,steps,here,parts⟩ := joinRun (h := h) next (by rw [pos]; exact a.span)
  have fields (d : Nat) : field u d = word s (framePtr j) d := by
    rw [field,pos,word,MachineState.getMem,keep.mem]; rfl
  have cur : TopSeek.live u = TopSeek.live s := by rw [TopSeek.live,fields,TopSeek.live,field,ptr]
  have mode : batch u = batch s := by rw [batch,keep.regs _ (by decide)]; rfl
  have lazy : batch s = false := by rw [batch,a.pass]; rfl
  have dr : TopSeek.draw u = framePtr (source j n) := by
    rw [TopSeek.draw,fields,fields,a.left,a.index,a.select.1]
  have other : TopSeek.other u = framePtr (peer j n) := by
    rw [TopSeek.other,fields,fields,a.left,a.index,a.select.2]
  rw [joinCost,cur,mode] at steps
  rw [joinPC,cur,mode] at here
  refine ⟨_,run.trans steps,here,keep.trans parts.toKept,?_,parts.drawn.trans dr,
    parts.partner.trans other,?_,?_,parts.cursor.trans (fields _)⟩
  · rw [parts.frame,cur,mode,lazy,Bool.or_false,pos,dr]
  · rw [parts.step,fields,a.index]
  · rw [parts.bit,fields,a.index,a.bit]

theorem descendRun (a : Parent s j n) (pc : s.pc = h.seek)
    (ptr : s.getReg .x4 = framePtr j) (room : openAt s j)
    (fresh : word s (framePtr j) 28 = 0) :
    ∃ t, Steps image s (tests j+12) (tests j+12) t ∧ t.pc = h.seek ∧
      t.getReg .x4 = framePtr (source j n) ∧ Kept s t := by
  obtain ⟨t,run,next,keep,node,_⟩ := parentJoin (h := h) a pc ptr room
  have cur : TopSeek.live s = false := by rw [TopSeek.live,field,ptr,fresh]; rfl
  have lazy : batch s = false := by rw [batch,a.pass]; rfl
  simp only [joinCost,joinPC,cur,lazy,Bool.false_eq_true,if_false] at run next node
  rw [loc,Nat.mul_zero,BitVec.add_zero] at next
  exact ⟨_,run,next,node,keep⟩

#print axioms seekRun
#print axioms joinRun
#print axioms nodeTest
#print axioms parentJoin
#print axioms descendRun
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.First
