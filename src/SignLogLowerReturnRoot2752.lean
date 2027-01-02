import SignLogLowerReturnSync2752
import SignLogLowerReturnPermit2752
import SignLogHeapResumeSeek2752

/-! At the matched root, jump to the offer and carry the physical
callback witness through the synchronized comparison. -/
namespace Alias29.U2752.SignerLog.Scan.Offers
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv (Steps)
open Alias29.U2752.Signer.Scan
open Attached (Layer resultPC)
open Attached.Route.LowerCall (parent Preserved Environment Again slots)
open Stores.UpperOffer (regs count query Outside)
open Stores.UpperOffer.Callback (Veto Away Unchanged drawn decoded index status)
open Uniform2752.CountScreen (layer)
open Uniform2752.CountScreen.Draw (accept)
open Alias29.U2752.LogHeap.Logical (Inputs Heap RootHit AtSeek Same Side
  query_congr query_eq again_seek)
open Alias29.U2752.Issued (QueryAt)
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

/-- The root hit reaches its offer ECALL after one jump and the callback setup. -/
theorem root_ecall_credit (h : Hash) (hit : RootHit l I H s) (env : Environment l s)
    (pos : 0 < slots s) :
    ∃ u cycles, Steps image s 40 cycles u ∧ QueryAt image (query (parent l) s) u ∧
      slots u + 1 = slots s := by
  obtain ⟨v,jump,pc,rg,mem⟩ := hit.jump
  have same : Same v s := ⟨rg,mem⟩
  have credit : slots v = slots s := by
    unfold slots count
    rw [same.word32]
  have snap : regs v = regs s := by unfold regs; simp only [rg]
  obtain ⟨u,pre,ask,debit⟩ := priced_enter_ecall pc
    ((rg _).trans hit.real.regs.control) ((rg _).trans env.state)
    (by rw [credit]; exact pos) (by rw [snap]; exact hit.pair)
  obtain ⟨path,trace⟩ := jump.sound h
  obtain ⟨_,move⟩ := recover path trace
  rw [query_congr (parent l) same] at ask
  exact ⟨u,_,move.trans pre,ask,debit.trans credit⟩

/-- The physical callback reports status one precisely for a screened draw at its carry. -/
theorem screened_offer_status (l : Layer) (s : MachineState) (a : BitVec 256) :
    accept (parent l).idx (s.getMem 0x18f0).toNat
      (fun d => decide ((layer (parent l).idx).Screened d)) a = true ↔
    status (parent l) s a = 1 := by
  let tree := parent l
  have accepted : accept tree.idx (s.getMem 0x18f0).toNat
      (fun d => decide ((layer tree.idx).Screened d)) a = true ↔
      drawn tree s a ∧ (layer tree.idx).Screened (decoded tree a) := by
    unfold accept
    rw [Uniform2752.CountScreen.Draw.decode_eq tree.lt]
    by_cases small : (Uniform2752.CountScreen.Draw.read a).toNat < Uniform2752.CountScreen.Draw.cutoff tree.idx
    · simp [small,drawn,decoded,index,Option.any_some,Bool.and_eq_true,beq_iff_eq]
    · simp [small,drawn,Option.any_none]
  change accept tree.idx (s.getMem 0x18f0).toNat
      (fun d => decide ((layer tree.idx).Screened d)) a = true ↔ status tree s a = 1
  rw [accepted]
  unfold status
  by_cases wasDrawn : drawn tree s a
  · rw [if_pos wasDrawn]
    by_cases screened : (layer tree.idx).Screened (decoded tree a)
    · simp [wasDrawn,screened]
    · rw [if_neg screened]
      split <;> simp [wasDrawn,screened] <;> decide
  · simp [wasDrawn] <;> decide

/-- The accepted-answer predicate at the root hit, using a fixed carried value. -/
def screenedRootOffer (l : Layer) (h : Hash) (carry : ℕ) (s : MachineState) : Bool :=
  accept (parent l).idx carry (fun d => decide ((layer (parent l).idx).Screened d))
    (h (query (parent l) s))

theorem RootAction.resume_screened_false {carry : ℕ} (act : RootAction h l s u t k)
    (again : Again h l u t) (fixed : (s.getMem 0x18f0).toNat = carry) :
    screenedRootOffer l h carry s = false := by
  rw [Bool.eq_false_iff]
  intro accepted
  have same : screenedRootOffer l h (u.getMem 0x18f0).toNat u = true := by
    rw [screenedRootOffer,act.same.mem 0x18f0,query_congr (parent l) act.same,fixed]
    exact accepted
  exact (by decide : (0 : Word) ≠ 1)
    ((again_zero again).symm.trans ((screened_offer_status l u _).mp same))

theorem RootAction.selected_screened_true {carry : ℕ} (act : RootAction h l s u t k)
    (selected : t.getReg .x10 = 1) (fixed : (s.getMem 0x18f0).toNat = carry) :
    screenedRootOffer l h carry s = true := by
  have one : status (parent l) u (h (query (parent l) u)) = 1 := by
    rcases act.result with ⟨_,_,zero,_⟩ | ⟨_,done⟩
    · exact False.elim ((by decide : (0 : Word) ≠ 1) (zero.symm.trans selected))
    · cases done.exit with
      | stop _ back => exact False.elim ((by decide : (4 : Word) ≠ 1) (back.2.symm.trans selected))
      | last _ _ back => exact False.elim ((by decide : (0 : Word) ≠ 1) (back.2.symm.trans selected))
      | resume _ _ go => exact False.elim ((by decide : (0x2000 : Word) ≠ 1) (go.src.symm.trans selected))
      | veto _ _ back => exact False.elim ((by decide : (0 : Word) ≠ 1) (back.2.symm.trans selected))
      | select yes _ _ _ => exact yes
  have accepted := (screened_offer_status l u _).mpr one
  rw [act.same.mem 0x18f0,query_congr (parent l) act.same,fixed] at accepted
  exact accepted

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

#print axioms rootAction
#print axioms screened_offer_status
#print axioms RootAction.resume_screened_false
#print axioms RootAction.selected_screened_true
#print axioms rootPair
#print axioms RootAction.resumeAt
end Alias29.U2752.SignerLog.Scan.Offers
