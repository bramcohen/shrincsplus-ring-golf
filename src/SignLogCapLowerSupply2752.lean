import SignLogOfferReserve2752
import SignLogOfferLoop2752
import SignLogOfferStart2752
import SignLogCapCountRows2752
import SignLogCapLowerBoot2752
import SignLogCapLowerFinish2752

namespace Alias29.U2752.SignerLog.Scan.Offers
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Attached (Layer)
open Attached.Route.LowerCall (parent)
open Stores.UpperOffer (Tree count)
open Stores.UpperOffer (post Same Restored remaining status ports)
variable {l : Layer} {s t u v : MachineState} {h : Hash} {k c : Nat}

private theorem head_steps (pc : s.pc = (parent l).pc 22) (go : s.getReg .x10 ≠ 4) :
    ∃ t, Steps image s 15 15 t ∧
      t.pc = (if s.getReg .x10 = 0 then (parent l).pc 37 else (parent l).pc 47) ∧
      Restored s t := by
  obtain ⟨u,run,_,pos,zero,x,f⟩ := restored pc
  let v := u.setPC ((parent l).pc 36)
  have ok : Walk.short (before l) 13 s.pc := by rw [pc]; cases l <;> decide +kernel
  have pre := (Walk.shorter l (before_old l) (before_new l) ok run le_rfl).1
  have act (off : BitVec 13) : ordinaryStep u (.base (.BEQ .x9 .x0 off)) = some v := by
    have ne := mt zero.mp go
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,if_true,pos,
      show u.getReg .x0 = 0 from rfl,beq_false_of_ne ne,Bool.false_eq_true,if_false]
    unfold v
    cases l <;> rfl
  have pos' : v.pc = (parent l).pc 36 := rfl
  have e := Stores.UpperOffer.run (parent l) 36 1 status (by decide) (by decide) rfl v pos' trivial
  have one : Walk.short (suffix l) 1 v.pc := by rw [pos']; cases l <;> decide +kernel
  have last := (Walk.shorter l (suffix_old l) (suffix_new l) one e le_rfl).1
  have middle : Steps image u 2 2 (post status.res v ((parent l).pc 36)) :=
    .step (branch_new pos) (act _) last
  refine ⟨_,pre.trans middle,?_,⟨f.ctrl,f.state,f.snapshot,f.mem⟩⟩
  have val : v.getReg .x10 = s.getReg .x10 := x
  simp only [post,SymState.toState_pc,status.res,E.eval,CmpOp.eval,bne_iff_ne,val]
  change (if s.getReg .x10 ≠ 0 then 0x102c else 0x1004) + ((parent l).pc 36 - 0x1000) = _
  split_ifs <;> first | contradiction | (cases l <;> rfl)

private theorem meter_more {h : Tree} (pc : s.pc = h.pc 37) (ctrl : s.getReg .x3 = 0xb2000) :
    ∃ t, Steps Signer.image s 2 2 t ∧ t.pc = (if count s = 0 then h.pc 55 else h.pc 39) ∧
      Same s t := by
  have ok : remaining.res.obligs s := by
    simp only [Result.obligs,remaining.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ctrl]
    decide
  let u := post remaining.res s (h.pc 37)
  have val : u.getReg .x8 = (count s).zeroExtend 64 := by
    simp only [u,post,SymState.toState_getReg,remaining.res,RegFile.get,E.eval,BinOp.eval,ctrl]
    rfl
  refine ⟨u,Stores.UpperOffer.run h 37 2 remaining (by decide) (by decide) rfl s pc ok,?_,⟨ctrl,rfl,rfl,rfl⟩⟩
  change (if u.getReg .x8 == 0 then 0x1048 else 0x1008) + (h.pc 37 - 0x1000) = _
  simp only [val,beq_iff_eq,Stores.UpperOffer.count_zero]
  split <;> cases h <;> rfl

theorem continue_prefix (pc : s.pc = (parent l).pc 22) (no : s.getReg .x10 = 0)
    (more : count s ≠ 0) : ∃ t, Steps image s 24 24 t := by
  obtain ⟨v,pre,pos,f⟩ := head_steps pc (by rw [no]; decide)
  have here := pos.trans (if_pos no)
  obtain ⟨u,test,whereAt,g⟩ := meter_more here f.ctrl
  rw [f.count,if_neg more] at whereAt
  have two : Walk.short (suffix l) 2 v.pc := by rw [here]; cases l <;> decide +kernel
  have r := (Walk.shorter l (suffix_old l) (suffix_new l) two test le_rfl).1
  have d := f.thenSame g
  have valid : ports.res.obligs u := by
    simp only [Result.obligs,ports.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,d.ctrl]
    decide
  have port := Stores.UpperOffer.run (parent l) 39 7 ports (by decide) (by decide) rfl u whereAt valid
  have seven : Walk.short (suffix l) 7 u.pc := by rw [whereAt]; cases l <;> decide +kernel
  have z := (Walk.shorter l (suffix_old l) (suffix_new l) seven port le_rfl).1
  exact ⟨_,(pre.trans r).trans z⟩

theorem continue_cost (pc : s.pc = (parent l).pc 22) (no : s.getReg .x10 = 0)
    (more : count s ≠ 0) (run : Steps image s k c t) (le : k ≤ 25) : c ≤ 28 := by
  obtain ⟨v,pre⟩ := continue_prefix pc no more
  by_cases small : k ≤ 24
  · obtain ⟨_,_,eq⟩ := subtract (k := 24-k) run pre (by omega)
    omega
  · obtain ⟨_,last,eq⟩ := subtract (k := k-24) pre run (by omega)
    have := max_cycles last
    omega
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Attached (Layer)
open Attached.Route.LowerCall (parent link)
open Stores.UpperOffer (count)
open Uniform2752.Digest (Place)
open Attached.Route.LowerCall (Environment Stop End Again slots kept)
variable {l : Layer} {s t u : MachineState} {h : Hash} {p : Place}

open Attached.Route.LowerCall (Transfer)

theorem oriented_price (h : Hash) (env : Environment l s) (start : Stop p l s)
    (small : pad s < 14) :
    ∃ t n, FixedSegment image h (fun w => w = t) s 1 n ∧
      ((End p l s t ∧ n ≤ 150 + reserve s) ∨
       (Again h l s t ∧ slots t + 1 = slots s ∧ n ≤ 150 + bonus l h s)) := by
  have spare : 65536 ≤ reserve s := by unfold reserve; omega
  rcases start.pc with short|pc
  · obtain ⟨t,r,c,back,zero,sp,mem⟩ := miss h short start.ctrl env.link
    obtain ⟨o,run⟩ := recover r c
    have := max_cycles run
    exact ⟨t,o+0,(FixedSegment.steps run (FixedSegment.next (post := fun w => w = t) rfl)).weaken (by decide) le_rfl,
      .inl ⟨.miss env (back.trans (link l).symm) zero sp mem,by omega⟩⟩
  by_cases empty : count s = 0
  · obtain ⟨t,r,c,back,zero,sp,mem⟩ := exhausted h pc start.ctrl env.link empty
    obtain ⟨o,run⟩ := recover r c
    have := max_cycles run
    exact ⟨t,o+0,(FixedSegment.steps run (FixedSegment.next (post := fun w => w = t) rfl)).weaken (by decide) le_rfl,
      .inl ⟨.miss env (back.trans (link l).symm) zero sp mem,by omega⟩⟩
  obtain ⟨u,_,_,entry,out⟩ := priced_enter h pc start.ctrl env.state empty (start.pair pc empty)
  obtain ⟨v,j,c,body,d,cap,missCost,_⟩ := OfferPath.afterAnswer l out env.state
    (allCounts.tables env.tab (parent l))
  obtain ⟨t,k,p2,q2,last,result⟩ := conclusion pc empty start env d
  obtain ⟨b,ret,low⟩ := return_cost d.back.pc p2 q2 last
  have rest : FixedSegment image h (fun w => w = t) u 0 (c+b+0) :=
    .steps (body.steps.trans ret) (.next rfl)
  have whole := entry.bind (final := fun w => w = t) (b' := 0) (o' := c+b+0)
    (fun w e => by change w = u at e; subst w; exact rest)
  refine ⟨t,_,whole,?_⟩
  rcases result with done|⟨again,left⟩
  · exact .inl ⟨done,by omega⟩
  refine .inr ⟨again,left,?_⟩
  unfold bonus
  split
  · omega
  next bad =>
    have cut : count v ≠ 0 := by rw [d.back.debit,← again.done.debit]; exact again.more
    have := continue_cost d.back.pc (d.back.result.trans (again_zero again)) cut ret last
    have := missCost bad
    omega

def OrientedSearch (h : Hash) (p : Place) (l : Layer)
    (I : MachineState → Nat → Nat → Prop) : Prop :=
  ∀ s b o, I s b o → Environment l s →
    ∃ u c d left rest, FixedSegment image h (fun w => w = u) s c d ∧
      c + left ≤ b ∧ d + rest ≤ o + 56 ∧ Transfer s u ∧ pad u = pad s ∧
      Stop p l u ∧ (∀ t, Again h l u t → I t left rest)

variable {b o f c d g : Nat} {I : MachineState → Nat → Nat → Prop}

private theorem join_fixed (x : FixedSegment image h (fun w => w = t) s b o)
    (y : FixedSegment image h (fun w => w = u) t c d) :
    FixedSegment image h (fun w => w = u) s (b+c) (o+d) := by
  refine x.bind ?_
  intro w e
  change w = t at e
  subst w
  exact y

theorem oriented_loop (search : OrientedSearch h p l I) (start : I s b o)
    (env : Environment l s) (pos : 0 < slots s) (small : pad s < 14) :
    ∃ t, FixedSegment image h (fun w => w = t) s
      (b + slots s) (o + 206 * slots s + reserve s) ∧ End p l s t := by
  generalize hslots : Attached.Route.LowerCall.slots s = fuel
  induction fuel using Nat.strong_induction_on generalizing s b o with
  | h fuel ih =>
    obtain ⟨u,c,d,left,rest,first,hc,hd,tr,eq,stopAt,next⟩ := search s b o start env
    have rem := tr.slots_eq
    have state := tr.env env
    have sr : reserve u = reserve s := by unfold reserve; rw [eq]
    have su : pad u < 14 := eq.trans_lt small
    obtain ⟨v,n,cb,out⟩ := oriented_price h state stopAt su
    have used := join_fixed first cb
    rcases out with ⟨done,cap⟩ | ⟨again,lt,cap⟩
    · exact ⟨v,used.weaken (by omega) (by omega),done.pre tr.frame⟩
    obtain ⟨sv,paid⟩ := again_bonus again su
    obtain ⟨t,tail,done⟩ :=
      ih (Attached.Route.LowerCall.slots v) (by omega) (s := v) (b := left) (o := rest)
        (next v again) (again.env state) (again_slots again) sv rfl
    exact ⟨t,(join_fixed used tail).weaken (by omega) (by omega),
      done.pre (tr.frame.trans (kept again.done))⟩
end

section
open Alias29.U2752.Signer.Scan
open Attached (Layer resultPC)
open Attached.Route (Request Report)
open Attached.Route.LowerCall (Preserved)
open PathWindow (setupCost)
open Uniform2752.Digest (Place Mark)
open LogCap (extra rowCost CountedSupply Tables ScanAt)
variable {l : Layer} {p : Place} {s old decoded : MachineState} {h : Hash} {n k : ℕ}

def OrientedAfter (h : Hash) (p : Place) (l : Layer) (s : MachineState) : Prop :=
  ∀ u v, LowerFrames.Leaf l (resultPC l) s u → Leaf.Built l h u v →
    ∃ I, OrientedSearch h p l I ∧ ∀ w, LogHeap.First l v w →
      ∃ b o, I w b o ∧ b ≤ 2*totalRecords l ∧ 40 + setupCost l + o ≤ work l

theorem oriented_report (req : Request extra old decoded p n k l s)
    (tab : Tables s) (run : OrientedAfter h p l s) :
    ∃ t, Report extra p l s t ∧ Preserved s t ∧ Tables t ∧
      FixedSegment image h (Eq t) s (rowCost l).1 ((rowCost l).2 - 3082492) := by
  obtain ⟨u,v,lead,built,front⟩ := LogCap.built req h
  obtain ⟨pc,env,zero,keep⟩ := after_builder req tab lead built
  obtain ⟨I,search,start⟩ := run u v lead built
  obtain ⟨w,first,ready,here,small⟩ := begin_search h pc env zero
  obtain ⟨b,o,init,hb,ho⟩ := start w ready
  obtain ⟨pos,cap,price,_⟩ := ceilings l
  have slotsEq := initial_slots ready
  obtain ⟨t,last,done⟩ := oriented_loop search init here (by omega) (by omega)
  have out := done.pre (keep.trans (installed ready))
  have tail : FixedSegment image h (Eq t) v (blocks l) (ordinary l) := by
    have step := first.fixed.bind (final := fun z => z = t) (b' := b + Attached.Route.LowerCall.slots w)
      (o' := o + 206*Attached.Route.LowerCall.slots w + reserve w)
      (by intro z e; change z = w at e; subst z; exact last)
    have flip := step.bind (final := Eq t) (b' := 0) (o' := 0)
      (fun z e => FixedSegment.next (Eq.symm (show z = t from e)))
    unfold reserve at flip
    rw [small] at flip
    exact flip.weaken (by omega) (by omega)
  have bound : FixedSegment image h (Eq t) v (LogCap.search l).1 (LogCap.search l).2 := by
    cases l <;> exact tail
  obtain ⟨a,d⟩ := LogCap.accounting l
  refine ⟨t,out.report extra_safe,out.frame,out.frame.counts tab,?_⟩
  rw [← a,← d,Nat.add_sub_cancel]
  exact front.bind fun z e => by cases e; exact bound

theorem oriented_supply {entry tree : MachineState} {mark : Mark} {i j : ℕ}
    (body : ∀ s fs old decoded p, ScanAt entry tree h mark fs i j old →
      Uniform2752.GiveUp.Phys.selectPhys mark fs
        (h (Alias29.Contest.SaltWire.index entry h i)) = some p →
      Request extra old decoded p (2^25-(i+1)) (26-(j+1)) l s → Tables s →
      OrientedAfter h p l s) : CountedSupply entry tree h mark i j l := by
  intro s fs old decoded p a sel req tab
  exact oriented_report req tab (body s fs old decoded p a sel req tab)
end

section
open Alias29.U2752.Signer.Scan.Attached (Layer)
open PathWindow (setupCost)
open Uniform2752.Digest (Place Mark)
open LogCap (CountedSupply)
theorem lower_search (h : Hash) (p : Place) (l : Layer) :
    OrientedSearch h p l (LogHeap.Meter.Entry p l) := by
  intro s b o entry _
  obtain ⟨u,c,d,left,rest,path,cb,co,pass,stop,again⟩ :=
    LogHeap.Meter.finish_entry h entry
  exact ⟨u,c,d,left,rest,path,cb,co,pass.transfer,congrArg BitVec.toNat pass.pad,stop,again⟩

theorem lower_after (h : Hash) (p : Place) (l : Layer) (s : MachineState) :
    OrientedAfter h p l s := by
  intro u v _ _
  refine ⟨LogHeap.Meter.Entry p l,lower_search h p l,?_⟩
  intro w first
  obtain ⟨b,o,entry,cb,co⟩ := LogHeap.Meter.first_entry p first
  have small : 40 + setupCost l ≤ 200000 := by cases l <;> decide
  have eq : LogHeap.Meter.work l = work l := by cases l <;> rfl
  rw [eq] at co
  exact ⟨b,o,entry,cb,by omega⟩

theorem lower_supply (entry tree : MachineState) (h : Hash) (mark : Mark) (i j : Nat)
    (l : Layer) : CountedSupply entry tree h mark i j l :=
  oriented_supply (fun s _ _ _ p _ _ _ _ => lower_after h p l s)
end

end Alias29.U2752.SignerLog.Scan.Offers
