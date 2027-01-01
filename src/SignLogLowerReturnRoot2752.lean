import SignLogLowerReturnSync2752
import SignLogLowerReturnPermit2752
import SignLogHeapResumeSeek2752

/-! At the matched root, jump to the offer and carry the physical
callback witness through the synchronized comparison. -/
namespace Alias29.U2752.SignerLog.Scan.Offers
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

#print axioms rootAction
#print axioms rootPair
#print axioms RootAction.resumeAt
end Alias29.U2752.SignerLog.Scan.Offers
