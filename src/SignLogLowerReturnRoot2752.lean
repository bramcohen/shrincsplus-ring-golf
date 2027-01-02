import SignLogLowerReturnSetup2752
import SignLogIndexedOffers2752
import SignLogLowerReturnPermit2752
import SignLogHeapResumeSeek2752
namespace Alias29.U2752.SignerLog.Scan.Offers
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Attached (Layer resultPC)
open Attached.Route.LowerCall (parent Safe Preserved Environment kept)
open Stores.UpperOffer (Pair regs count query Outside)
open Stores.UpperOffer.Callback (Away Unchanged Completed Decision status)
open TargetStages (stop)
open TargetStages.Issue (Prefix TracePrefix)
open TargetStages.Retry.A5 (BankFrame)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

variable {l : Layer} {s t u : MachineState} {h : Hash} {a : BitVec 256}

def CallbackResult (l : Layer) (s t : MachineState) (a : BitVec 256) : Prop :=
  (status (parent l) s a = 4 ∧ t.pc = resultPC l ∧ t.getReg .x10 = 0 ∧
    t.getReg .x2 = 0x18d0) ∨
  (status (parent l) s a ≠ 4 ∧ Completed (parent l) s t a)

theorem bankAway (q : Word) (lo : 0x800000 ≤ q.toNat) : Away q := by
  refine ⟨by unfold Outside; omega,by omega,by omega,?_⟩
  rintro rfl
  exact absurd lo (by decide)

theorem callbackReturn (h : Hash) (d : Decision (parent l) s u a)
    (ra : s.getMem 0xb2000 = resultPC l) (pair : Pair (regs s)) :
    ∃ t k, Prefix image h (stop l) u t k ∧ TracePrefix h (stop l) u t k [] ∧
      k ≤ 25 ∧ Preserved s t ∧ BankFrame s t ∧ CallbackResult l s t a := by
  by_cases four : status (parent l) s a = 4
  · have link := (d.back.frame 0xb2000 (by unfold Away Outside Unchanged; decide)).trans ra
    obtain ⟨v,path,tr,pc,zero,sp,mem⟩ := refused h d.back.pc (d.back.result.trans four) link
    refine ⟨v,17,path,tr,by decide,?_,?_,.inl ⟨four,pc,zero,sp.trans d.back.state⟩⟩
    · intro q safe
      refine (congrFun mem q).trans (d.back.frame q ⟨?_,?_,?_,?_⟩)
      · unfold Outside
        unfold Safe at safe
        omega
      · unfold Safe at safe
        omega
      · unfold Safe at safe
        omega
      · rintro rfl
        exact absurd safe (by unfold Safe; decide)
    · intro q lo _
      exact (congrFun mem q).trans (d.back.frame q (bankAway q lo))
  obtain ⟨v,k,path,tr,bound,exit⟩ := decision_return h d ra pair
  rcases exit with bad|out
  · exact (four bad.1).elim
  refine ⟨v,k,path,tr,bound,kept out,?_,.inr ⟨four,out⟩⟩
  intro q lo _
  exact out.frame q (bankAway q lo) (by rintro rfl; exact absurd lo (by decide))

theorem pricedCallback (h : Hash) (env : Environment l s) (pc : s.pc = (parent l).base)
    (ctrl : s.getReg .x3 = 0xb2000) (more : count s ≠ 0) (pair : Pair (regs s)) :
    ∃ t k, Prefix image h (stop l) s t k ∧ TracePrefix h (stop l) s t k [query (parent l) s] ∧
      FixedSegment image h (fun w => w = t) s 1 (173 + bonus l h s) ∧
      k ≤ 174 + bonus l h s ∧ Preserved s t ∧ BankFrame s t ∧
      CallbackResult l s t (h (query (parent l) s)) := by
  obtain ⟨u,p0,q0,entry,out⟩ := priced_enter h pc ctrl env.state more pair
  obtain ⟨v,j,c,body,d,cap,missCost,_⟩ := OfferPath.afterAnswer l out env.state
    (allCounts.tables env.tab (parent l))
  obtain ⟨p1,q1⟩ := body.run.sound h
  obtain ⟨t,k,p2,q2,last,frame,banks,result⟩ := callbackReturn h d env.link pair
  obtain ⟨b,ret,small⟩ := return_cost d.back.pc p2 q2 last
  have steps := body.bound
  have jb := body.steps.le_cycles
  have kb := ret.le_cycles
  -- Off the draw branch the entry, body and return cost at most 39 + 73 + 61.
  have allowance : 39 + (c+b+0) ≤ 173 + bonus l h s := by
    unfold bonus
    split
    · omega
    next bad =>
      have := missCost bad
      omega
  refine ⟨t,_,p0.trans (p1.trans p2),q0.trans (q1.trans q2),?_,by omega,frame,banks,result⟩
  have rest : FixedSegment image h (fun w => w = t) u 0 (c+b+0) :=
    .steps (body.steps.trans ret) (.next rfl)
  have whole := entry.bind (final := fun w => w = t) (b' := 0) (o' := c+b+0)
    (fun w e => by change w = u at e; subst w; exact rest)
  exact whole.weaken le_rfl allowance
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Attached (Layer resultPC)
open Attached.Route.LowerCall (parent link Safe Again slots kept)
open Stores.UpperOffer (regs count query Children)
open Stores.UpperOffer.Callback (Completed Back Veto status drawn refusals)
open Alias29.U2752.LogHeap.Logical (Side status_eq offer_sync)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

variable {l : Layer} {s t u v : MachineState} {h : Hash} {a : BitVec 256}

theorem noFourBack (c : Completed (parent l) s t a)
    (ne : status (parent l) s a ≠ 4) (back : Back (parent l) t 4) : False := by
  cases c.exit with
  | stop four _ => exact ne four
  | last _ _ b | veto _ _ b => exact absurd (back.2.symm.trans b.2) (by decide)
  | resume _ _ r => exact absurd (back.2.symm.trans r.src) (by decide)
  | select _ _ b _ => exact absurd (back.2.symm.trans b.2) (by decide)

theorem nextSide (sd : Side l s u) (q : query (parent l) s = query (parent l) u)
    (c : Completed (parent l) s t (h (query (parent l) s)))
    (d : Completed (parent l) u v (h (query (parent l) u))) : Side l t v := by
  have digit : Safe (parent l).offset := by cases l <;> unfold Safe <;> decide
  have tree : Safe 4320 := by unfold Safe; decide
  have target : Safe 0x18f0 := by unfold Safe; decide
  refine ⟨((kept c) _ digit).trans (sd.digit.trans ((kept d) _ digit).symm),?_,
    ((kept c) _ target).trans (sd.target.trans ((kept d) _ target).symm),?_,?_⟩
  · rw [kept c _ tree,kept d _ tree]
    exact sd.parent
  · rw [c.pad,d.pad,q]
    simp only [refusals,drawn,sd.target,sd.pad]
  · rw [c.debit,d.debit,sd.count]

theorem debitOne (c : Completed (parent l) s t a) (more : count s ≠ 0) :
    slots t + 1 = slots s := by
  have le : 1 ≤ slots s := by
    apply Nat.pos_of_ne_zero
    intro e
    exact more (BitVec.eq_of_toNat_eq e)
  unfold slots at le ⊢
  rw [c.debit,BitVec.toNat_sub_of_le (show (1 : BitVec 32) ≤ count s from le),
    show (1 : BitVec 32).toNat = 1 from rfl]
  omega

def CallbackPair (h : Hash) (l : Layer) (s t u v : MachineState) : Prop :=
  (t.pc = resultPC l ∧ t.getReg .x10 = 0 ∧ t.getReg .x2 = 0x18d0 ∧
    v.pc = resultPC l ∧ v.getReg .x10 = 0 ∧ v.getReg .x2 = 0x18d0) ∨
  (Again h l s t ∧ Again h l u v ∧ Side l t v ∧ slots t + 1 = slots s) ∨
  (Completed (parent l) s t (h (query (parent l) s)) ∧
    Completed (parent l) u v (h (query (parent l) u)) ∧
    Back (parent l) t 1 ∧ Back (parent l) v 1 ∧ ¬ Veto s ∧
    Children s (regs s) t ∧ Children u (regs u) v)

theorem sameCallback (sd : Side l s u) (q : query (parent l) s = query (parent l) u)
    (veto : Veto s ↔ Veto u) (ps : s.pc = (parent l).base) (pu : u.pc = (parent l).base)
    (more : count s ≠ 0)
    (left : CallbackResult l s t (h (query (parent l) s)))
    (right : CallbackResult l u v (h (query (parent l) u))) :
    CallbackPair h l s t u v := by
  have eq : status (parent l) s (h (query (parent l) s)) =
      status (parent l) u (h (query (parent l) u)) := by
    rw [q,status_eq sd]
  rcases left with ⟨four,pt,zt,bt⟩ | ⟨ne,c⟩
  · rcases right with ⟨_,pv,zv,bv⟩ | ⟨ne',_⟩
    · exact .inl ⟨pt,zt,bt,pv,zv,bv⟩
    · exact (ne' (eq.symm.trans four)).elim
  rcases right with ⟨four,_⟩ | ⟨_,d⟩
  · exact (ne (eq.trans four)).elim
  rcases offer_sync h c d q sd veto with ⟨b,_⟩ | ⟨b,b'⟩ | ⟨r,r',pos⟩ | ⟨b,b',good,k,k'⟩
  · exact (noFourBack c ne b).elim
  · exact .inl ⟨b.1.trans (link l),b.2,c.base,b'.1.trans (link l),b'.2,d.base⟩
  · have mt : count t ≠ 0 := by rw [c.debit]; exact pos
    have mv : count v ≠ 0 := by rw [d.debit,← sd.count]; exact pos
    exact .inr (.inl ⟨⟨c,r,mt,ps⟩,⟨d,r',mv,pu⟩,nextSide sd q c d,debitOne c more⟩)
  · exact .inr (.inr ⟨c,d,b,b',good,k,k'⟩)
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Attached (Layer resultPC)
open Attached.Route.LowerCall (parent Preserved Environment Again slots)
open Stores.UpperOffer (regs count query Outside)
open Stores.UpperOffer.Callback (Veto Away Unchanged)
open Alias29.U2752.LogHeap.Logical (Inputs Heap RootHit AtSeek Same Side
  query_congr query_eq again_seek)
open TargetStages (stop)
open TargetStages.Issue (Prefix TracePrefix)
open TargetStages.Retry.A5 (BankFrame)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

variable {l : Layer} {I : Inputs} {H : Heap} {h : Hash}
  {s u t b v z : MachineState} {k j : ℕ}

structure RootAction (h : Hash) (l : Layer) (s u t : MachineState) (k : ℕ) : Prop where
  same : Same u s
  pc : u.pc = (parent l).base
  env : Environment l u
  more : count u ≠ 0
  path : Prefix image h (stop l) s t k
  trace : TracePrefix h (stop l) s t k [query (parent l) s]
  price : FixedSegment image h (fun w => w = t) u 1 (173 + bonus l h u)
  cost : k ≤ 175 + bonus l h u
  frame : Preserved s t
  banks : BankFrame s t
  result : CallbackResult l u t (h (query (parent l) u))

theorem rootAction (h : Hash) (hit : RootHit l I H s) (env : Environment l s)
    (pos : 0 < slots s) : ∃ u t k, RootAction h l s u t k := by
  obtain ⟨u,jump,pc,rg,mem⟩ := hit.jump
  have same : Same u s := ⟨rg,mem⟩
  have frame : Preserved s u := fun q _ => same.mem q
  have eu : Environment l u :=
    ⟨(rg _).trans env.state,(same.mem _).trans env.link,frame.counts env.tab⟩
  have more : count u ≠ 0 := by
    unfold count
    rw [same.word32]
    intro e
    unfold slots count at pos
    rw [e] at pos
    exact absurd pos (by decide)
  have snap : regs u = regs s := by unfold regs; simp only [rg]
  obtain ⟨t,k,path,tr,price,cost,keep,banks,out⟩ := pricedCallback h eu pc
    ((rg _).trans hit.real.regs.control) more (by rw [snap]; exact hit.pair)
  obtain ⟨p,q⟩ := jump.sound h
  rw [query_congr (parent l) same] at tr
  exact ⟨u,t,1+k,same,pc,eu,more,p.trans path,q.trans tr,price,by omega,
    frame.trans keep,fun a lo hi => (banks a lo hi).trans (same.mem a),out⟩

theorem rootPair (a : RootAction h l s u t k) (d : RootAction h l b v z j)
    (left : RootHit l I H s) (right : RootHit l I H b) (sd : Side l s b) :
    query (parent l) s = query (parent l) b ∧ CallbackPair h l u t v z := by
  have q := query_eq left right sd
  have qu := (query_congr (parent l) a.same).trans (q.trans (query_congr (parent l) d.same).symm)
  have veto : Veto u ↔ Veto v := by
    have e : regs u = regs s := by unfold regs; simp only [a.same.1]
    have f : regs v = regs b := by unfold regs; simp only [d.same.1]
    unfold Veto
    rw [e,f]
    exact left.veto_iff.trans right.veto_iff.symm
  exact ⟨q,sameCallback (sd.congr a.same d.same) qu veto a.pc d.pc a.more a.result d.result⟩

theorem RootAction.resumeAt (a : RootAction h l s u t k) (hit : RootHit l I H s)
    (tree : s.getMem 0xb2008 = I.tree) (again : Again h l u t) (small : pad s < 14) :
    AtSeek l I H t ∧ Environment l t ∧ t.getMem 0xb2008 = I.tree ∧
    0 < slots t ∧ slots t + 1 = slots s ∧ pad t < 14 ∧
    k + reserve t ≤ 175 + reserve s := by
  have saved := (a.same.mem 0xb2008).trans tree
  have eq : pad u = pad s := by unfold pad; rw [a.same.mem]
  have rem : reserve u = reserve s := by unfold reserve; rw [eq]
  have num : slots u = slots s := by unfold slots count; rw [a.same.word32]
  obtain ⟨lt,charge⟩ := again_bonus again (eq.trans_lt small)
  have cost := a.cost
  exact ⟨again_seek hit a.same again saved,again.env a.env,
    (again.done.frame _ (by unfold Away Outside Unchanged; decide) (by decide)).trans saved,
    again_slots again,(debitOne again.done a.more).trans num,lt,by omega⟩
end
end Alias29.U2752.SignerLog.Scan.Offers
