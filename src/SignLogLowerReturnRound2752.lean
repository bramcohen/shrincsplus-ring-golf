import SignLogLowerReturnEnd2752

/-! Classify each paired round by the physical result register. In the
resume case the side equality is threaded into the next pair of seeks. -/
namespace Alias29.U2752.LogHeap.Logical.Traverse
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall (parent Again Preserved slots)
open Signer.Scan.Stores.UpperOffer (query regs)
open SignerLog.Scan.TargetStages (stop)
open SignerLog.Scan.TargetStages.Issue (Prefix TracePrefix)
open SignerLog.Scan.TargetStages.Retry.A5 (BankFrame)
open SignerLog.Scan.Offers (RootAction rootPair rootAction reserve)
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

variable {l : Layer} {I : Inputs} {h : Hash} {H G : Heap} {L M : Ledger}
  {s t u v a b c z : MachineState} {k j i m : ℕ} {qs rs : List Query}

inductive Turn where
  | more
  | done (tag : Option Heap)

def turn (G : Heap) (v : MachineState) : Turn :=
  if v.getReg .x10 = 0 then .done none
  else if v.getReg .x10 = 1 then .done (some G) else .more

def Response (l : Layer) (I : Inputs) (h : Hash) (u v : MachineState) : Turn → Prop
  | .more => Again h l u v
  | .done tag => FinishAt h l I tag v

theorem pairedTurn (p : Place) (lk : Links l G)
    (left : RootHit l I G t) (right : RootHit l I G b)
    (act : RootAction h l t u v j) (other : RootAction h l b c z m) (sd : Side l t b) :
    query (parent l) t = query (parent l) b ∧
      Response l I h u v (turn G v) ∧ Response l I h c z (turn G v) ∧
      (turn G v = .more → Side l v z) := by
  obtain ⟨eq,pair⟩ := rootPair act other left right sd
  refine ⟨eq,?_⟩
  rcases pair with ⟨pt,zero,sp,pz,zero',sp'⟩ | ⟨ag,bg,side,_⟩ | ⟨d,e,back,back',_⟩
  · have mode : turn G v = .done none := by rw [turn,if_pos zero]
    rw [mode]
    exact ⟨⟨pt,zero,sp⟩,⟨pz,zero',sp'⟩,fun h => by cases h⟩
  · have mode : turn G v = .more := by rw [turn,ag.next.src,if_neg (by decide),if_neg (by decide)]
    rw [mode]
    exact ⟨ag,bg,fun _ => side⟩
  · have mode : turn G v = .done (some G) := by rw [turn,back.2,if_neg (by decide),if_pos rfl]
    rw [mode]
    have a : regs u = regs t := by unfold regs; simp only [act.same.1]
    have b' : regs c = regs b := by unfold regs; simp only [other.same.1]
    exact ⟨⟨wonOfCallback left lk act d back p,u,by rw [a]; exact left.pair,d,back⟩,
      ⟨wonOfCallback right lk other e back' p,c,by rw [b']; exact right.pair,e,back'⟩,
      fun h => by cases h⟩

structure RepeatAt (l : Layer) (I : Inputs) (h : Hash) (H G : Heap) (qs : List Query)
    (s v : MachineState) : Prop where
  seek : AtSeek l I G v
  caller : Caller l I v
  path : ∃ i, Prefix SignerLog.image h (Alias29.U2752.SignerLog.Scan.TargetStages.stop l) s v i ∧ TracePrefix h (Alias29.U2752.SignerLog.Scan.TargetStages.stop l) s v i qs ∧
    i + roundRoom l G v ≤ roundRoom l H s
  frame : Preserved s v
  banks : BankFrame s v
  smaller : slots v < slots s
  debit : slots v + 1 = slots s

theorem SearchSpan.repeatAt (r : SearchSpan l I h G qs L M s t k)
    (paid : SearchCost l H G L M) (hit : RootHit l I G t)
    (act : RootAction h l t u v j) (ag : Again h l u v) :
    RepeatAt l I h H G (qs ++ [query (parent l) t]) s v := by
  obtain ⟨seek,env,tree,pos,dec,small,cost⟩ := act.resumeAt hit r.caller.saved ag r.caller.small
  refine ⟨seek,⟨env,tree,pos,small⟩,⟨k+j,r.path.trans act.path,r.trace.trans act.trace,
    r.nextRoom paid hit.act dec cost⟩,r.transfer.frame.trans act.frame,r.banks.trans act.banks,?_,
    dec.trans r.transfer.slots_eq⟩
  have debit := dec.trans r.transfer.slots_eq
  omega

theorem RepeatAt.append {tag : Option Heap} (a : RepeatAt l I h H G qs s v)
    (tail : FinishRun l I h G v tag rs z) : FinishRun l I h H s tag (qs ++ rs) z := by
  obtain ⟨i,p,q,cap⟩ := a.path
  obtain ⟨j,r,tr,cost⟩ := tail.path
  exact ⟨⟨i+j,p.trans r,q.trans tr,by omega⟩,a.frame.trans tail.frame,
    a.banks.trans tail.banks,tail.result⟩

#print axioms Response
#print axioms pairedTurn
#print axioms SearchSpan.repeatAt
#print axioms RepeatAt.append
end Alias29.U2752.LogHeap.Logical.Traverse
