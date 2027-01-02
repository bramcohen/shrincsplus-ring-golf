import SignLogLowerReturnRoot2752
import SignLogHeapFrameRun2752
import SignLogHeapSchedule2752
import SignLogHeapBudget2752
import SignLogHeapInitialPrice2752
import SignLogHeapOppTip2752
import SignLogRetainedSuccess2752
import SignLogRetainedReach2752
namespace Alias29.U2752.LogHeap.Logical.Traverse
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall (parent Preserved Safe Transfer Environment slots)
open Signer.Scan.Stores.UpperOffer (count)
open SignerLog.Scan.TargetStages.Issue (Prefix TracePrefix)
open SignerLog.Scan.TargetStages.Retry.A5 (BankFrame)
open SignerLog.Scan.Offers (pad reserve)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

variable {l : Layer} {I : Inputs} {h : Hash} {H G : Heap} {L M : Ledger}
  {s t u v : MachineState} {n k d e : ℕ} {qs : List Query} {Inv : Heap → Ledger → Prop}

theorem StepFrame.caller (fr : StepFrame h s t qs d) (a : AtSeek l I H s)
    (b : Outcome l I G t) : Transfer s t ∧ BankFrame s t := by
  have real : Realizes l I G t := b.elim (fun miss => miss.1) (fun hit => hit.real)
  obtain ⟨link,_,num⟩ := fr.1.saved
  exact ⟨⟨real.regs.state.trans a.real.regs.state.symm,link,num,fr.2.1⟩,fr.2.2.2.1⟩

theorem StepFrame.side (fr : StepFrame h s t qs d) (other : StepFrame h u v qs e)
    (sd : Side l s u) : Side l t v := by
  have digit : Safe (parent l).offset := by cases l <;> unfold Safe <;> decide
  have tree : Safe 4320 := by unfold Safe; decide
  have target : Safe 0x18f0 := by unfold Safe; decide
  refine ⟨(fr.2.1 _ digit).trans (sd.digit.trans (other.2.1 _ digit).symm),?_,
    (fr.2.1 _ target).trans (sd.target.trans (other.2.1 _ target).symm),
    fr.2.2.1.trans (sd.pad.trans other.2.2.1.symm),?_⟩
  · rw [fr.2.1 _ tree,other.2.1 _ tree]
    exact sd.parent
  · change extractWord32 (t.getMem 0xb2010) 0 = extractWord32 (v.getMem 0xb2010) 0
    rw [fr.1.saved.2.2,other.1.saved.2.2]
    exact sd.count

structure Caller (l : Layer) (I : Inputs) (s : MachineState) : Prop where
  env : Environment l s
  saved : s.getMem 0xb2008 = I.tree
  pos : 0 < slots s
  small : pad s < 14

structure SearchSpan (l : Layer) (I : Inputs) (h : Hash) (G : Heap) (qs : List Query)
    (L M : Ledger) (s t : MachineState) (k : ℕ) : Prop where
  result : Outcome l I G t
  path : Prefix SignerLog.image h (SignerLog.Scan.TargetStages.stop l) s t k
  trace : TracePrefix h (SignerLog.Scan.TargetStages.stop l) s t k qs
  frame : StepFrame h s t qs (M.steps - L.steps)
  steps : k + L.steps ≤ M.steps
  transfer : Transfer s t
  banks : BankFrame s t
  caller : Caller l I t
  reserve_eq : reserve t = reserve s

theorem SeekStop.realize (stop : SeekStop l I h Inv ⟨H,.seek,L⟩ n)
    (books : Books l Inv)
    (inv : Inv H L) (sh : Shape l H none) (at0 : AtSeek l I H s) (cs : Caller l I s) :
    let c : Config := ⟨H,.seek,L⟩
    let z := (succ l I h)^[n] c
    ∃ t k, SearchSpan l I h z.H (trail l I h c n) L z.L s t k := by
  intro c z
  have rules : FrameRules l I h (RootHit l I) Inv := step_frame books (fun _ _ x => x)
  obtain ⟨v,j,r,path,tr,fr,cap⟩ := frame_prefix (s := s) rules n c
    ⟨⟨at0,inv,sh⟩,fun e => by cases e⟩ stop.early
  have out : Outcome l I z.H v := (stopped_out stop.done r).1
  obtain ⟨transfer,banks⟩ := fr.caller at0 out
  have eq : pad v = pad s := by unfold pad; rw [fr.2.2.1]
  have cv : Caller l I v := ⟨transfer.env cs.env,fr.1.saved.2.1.trans cs.saved,
    by rw [transfer.slots_eq]; exact cs.pos,eq.trans_lt cs.small⟩
  exact ⟨v,j,out,path,tr,fr,cap,transfer,banks,cv,by unfold reserve; rw [eq]⟩
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall (slots)
open SignerLog.Scan.Offers (pad reserve credit blocks ordinary)
open LowerFrames (length count)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

def roundRoom (l : Layer) (H : Heap) (s : MachineState) :=
  potential l H + 233 * slots s + reserve s + 6528

variable {l : Layer} {I : Inputs} {h : Hash} {H G : Heap} {L M : Ledger}
  {s t u : MachineState} {k j : ℕ} {qs : List Query}

def SearchCost (l : Layer) (H G : Heap) (L M : Ledger) : Prop :=
  M.steps + potential l G ≤ L.steps + potential l H + 58 +
    (if G.active = 1 then 0 else 12 * 320 + 2627)

theorem SearchSpan.missRoom (r : SearchSpan l I h G qs L M s t k)
    (paid : SearchCost l H G L M) (miss : G.active ≠ 1) :
    k + 3 ≤ roundRoom l H s := by
  have := r.steps
  unfold SearchCost at paid
  rw [if_neg miss] at paid
  unfold roundRoom
  omega

theorem SearchSpan.lastRoom (r : SearchSpan l I h G qs L M s t k)
    (paid : SearchCost l H G L M) (root : G.active = 1) (last : j ≤ 175 + reserve t) :
    k + j ≤ roundRoom l H s := by
  have := r.steps
  have pos := r.caller.pos
  rw [r.transfer.slots_eq] at pos
  rw [r.reserve_eq] at last
  unfold SearchCost at paid
  rw [if_pos root] at paid
  unfold roundRoom
  omega

theorem SearchSpan.nextRoom (r : SearchSpan l I h G qs L M s t k)
    (paid : SearchCost l H G L M) (root : G.active = 1)
    (debit : slots u + 1 = slots t) (charge : j + reserve u ≤ 175 + reserve t) :
    k + j + roundRoom l G u ≤ roundRoom l H s := by
  have := r.steps
  rw [r.transfer.slots_eq] at debit
  rw [r.reserve_eq] at charge
  unfold SearchCost at paid
  rw [if_pos root] at paid
  unfold roundRoom
  omega

def startPrice (l : Layer) :=
  320 * Schedule.total l + 11 * (Schedule.squares l - capacity l 2 ^ 2) +
    2560 * capacity l 2 + 256 * 81920

theorem initialRoom (bound : potential l H₀ ≤ startPrice l)
    (init : slots s = credit l) (zero : pad s = 0) :
    10 + (403 + 74 * length l) + roundRoom l H₀ s ≤ blocks l + ordinary l := by
  have cap : 10 + (403 + 74 * length l) +
      (startPrice l + 233 * credit l + 14 * 65536 + 6528) ≤ blocks l + ordinary l := by
    cases l <;> decide +kernel
  unfold roundRoom reserve
  rw [init,zero]
  omega
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Attached (Layer)
open LowerFrames (count)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

theorem searchPrice (l : Layer) (H : Heap) : potential l H ≤ startPrice l := by
  have core := searchPriceCore l H
  have root := allowD_le l H
  have equal : capacity l 2 = capacity l 3 := Schedule.twin_cap l 1
  rw [← equal] at root
  unfold startPrice
  omega
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Attached (Layer resultPC)
open Signer.Scan.Attached.Route (Picked)
open Signer.Scan.Attached.Route.LowerCall (parent link Again Preserved slots)
open Signer.Scan.Stores.UpperOffer (Snapshot query)
open Signer.Scan.Stores.UpperOffer.Callback (Completed Back)
open SignerLog.Scan.TargetStages (stop)
open SignerLog.Scan.TargetStages.Issue (Prefix TracePrefix)
open SignerLog.Scan.TargetStages.Retry (SameCells)
open SignerLog.Scan.TargetStages.Retry.A5 (BankFrame SelectedUpper)
open SignerLog.Scan.Offers (RootAction last_bonus pad reserve)
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

variable {l : Layer} {I : Inputs} {h : Hash} {H G : Heap} {L M : Ledger}
  {s t u v b : MachineState} {k j : ℕ} {qs : List Query}

structure Won (l : Layer) (I : Inputs) (G : Heap) (t : MachineState) : Prop where
  pc : t.pc = resultPC l
  one : t.getReg .x10 = 1
  base : t.getReg .x2 = 0x18d0
  links : Links l G
  view : ∃ s, RootHit l I G s ∧ View s t
  digits : ∀ i, i < Signer.Scan.Attached.count l →
    (Signer.Scan.Reveal.digit t i).toNat < Signer.Scan.Attached.width l i

def FinishAt (h : Hash) (l : Layer) (I : Inputs) (tag : Option Heap) (t : MachineState) : Prop :=
  match tag with
  | none => t.pc = resultPC l ∧ t.getReg .x10 = 0 ∧ t.getReg .x2 = 0x18d0
  | some G => Won l I G t ∧ SelectedUpper h l t

theorem wonOfCallback (r : RootHit l I G s) (lk : Links l G)
    (act : RootAction h l s u t k) (done : Completed (parent l) u t (h (query (parent l) u)))
    (back : Back (parent l) t 1) (p : Place) : Won l I G t := by
  have tr := trail_congr (trail_pairs p r lk) act.same.1 act.same.2
  refine ⟨back.1.trans (link l),back.2,done.base,lk,⟨s,r,?_,?_,?_⟩,(tr.picked done back).digits⟩
  · exact (congrArg Snapshot.left done.snapshot).trans (act.same.1 .x17)
  · exact (congrArg Snapshot.right done.snapshot).trans (act.same.1 .x18)
  · intro q high
    obtain ⟨away,ne⟩ := high_away high
    exact (done.frame q away ne).trans (act.same.mem q)

theorem Won.shared (a : Won l I G t) (b : Won l I G v) (p : Place) :
    ∃ pairs, Picked p l pairs t ∧ Picked p l pairs v ∧ SameCells l p t v pairs := by
  obtain ⟨s,rs,vt⟩ := a.view
  obtain ⟨u,ru,vv⟩ := b.view
  obtain ⟨pairs,pt,pv,same,_⟩ := opp rs ru a.links vt vv p
  exact ⟨pairs,⟨pt.left,pt.right,pt.trail,a.digits⟩,
    ⟨pv.left,pv.right,pv.trail,b.digits⟩,same⟩

structure FinishRun (l : Layer) (I : Inputs) (h : Hash) (H : Heap) (s : MachineState)
    (tag : Option Heap) (qs : List Query) (t : MachineState) : Prop where
  path : ∃ i, Prefix SignerLog.image h (Alias29.U2752.SignerLog.Scan.TargetStages.stop l) s t i ∧
    TracePrefix h (Alias29.U2752.SignerLog.Scan.TargetStages.stop l) s t i qs ∧ i ≤ roundRoom l H s
  frame : Preserved s t
  banks : BankFrame s t
  result : FinishAt h l I tag t

theorem SearchSpan.fail (r : SearchSpan l I h G qs L M s t k)
    (paid : SearchCost l H G L M) (ne : G.active ≠ 1) :
    ∃ u, FinishRun l I h H s none qs u := by
  rcases r.result with ⟨real,pc,_⟩ | hit
  · obtain ⟨z,path,tr,ret,zero,sp,mem⟩ := SignerLog.Scan.Offers.miss h
      (pc.trans (missPC_eq l)) real.regs.control r.caller.env.link
    have trace := r.trace.trans tr
    rw [List.append_nil] at trace
    exact ⟨z,⟨k+3,r.path.trans path,trace,r.missRoom paid ne⟩,
      r.transfer.frame.trans (fun q _ => congrFun mem q),
      r.banks.trans (fun q _ _ => congrFun mem q),
      show FinishAt h l I none z from ⟨ret,zero,sp.trans r.caller.env.state⟩⟩
  · exact (ne hit.act).elim

theorem SearchSpan.finish {tag : Option Heap} (r : SearchSpan l I h G qs L M s t k)
    (paid : SearchCost l H G L M) (root : G.active = 1) (act : RootAction h l t u v j)
    (out : FinishAt h l I tag v) :
    FinishRun l I h H s tag (qs ++ [query (parent l) t]) v := by
  have small : pad u < 14 := by
    unfold pad
    rw [act.same.mem]
    exact r.caller.small
  have eq : reserve u = reserve t := by unfold reserve pad; rw [act.same.mem]
  have last : j ≤ 175 + reserve t := by
    rw [← eq]
    exact act.cost.trans (Nat.add_le_add_left (last_bonus small) _)
  exact ⟨⟨k+j,r.path.trans act.path,r.trace.trans act.trace,r.lastRoom paid root last⟩,
    r.transfer.frame.trans act.frame,r.banks.trans act.banks,out⟩
end
section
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

theorem SearchSpan.repeatAt (r : SearchSpan l I h G qs L M s t k)
    (paid : SearchCost l H G L M) (hit : RootHit l I G t)
    (act : RootAction h l t u v j) (ag : Again h l u v) :
    RepeatAt l I h H G (qs ++ [query (parent l) t]) s v := by
  obtain ⟨seek,env,tree,pos,dec,small,cost⟩ := act.resumeAt hit r.caller.saved ag r.caller.small
  refine ⟨seek,⟨env,tree,pos,small⟩,⟨k+j,r.path.trans act.path,r.trace.trans act.trace,
    r.nextRoom paid hit.act dec cost⟩,r.transfer.frame.trans act.frame,r.banks.trans act.banks,?_⟩
  rw [r.transfer.slots_eq] at dec
  omega

theorem RepeatAt.append {tag : Option Heap} (a : RepeatAt l I h H G qs s v)
    (tail : FinishRun l I h G v tag rs z) : FinishRun l I h H s tag (qs ++ rs) z := by
  obtain ⟨i,p,q,cap⟩ := a.path
  obtain ⟨j,r,tr,cost⟩ := tail.path
  exact ⟨⟨i+j,p.trans r,q.trans tr,by omega⟩,a.frame.trans tail.frame,
    a.banks.trans tail.banks,tail.result⟩
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall (parent Preserved slots)
open Signer.Scan.Stores.UpperOffer (query)
open SignerLog.Scan.TargetStages (permitted)
open SignerLog.Scan.Offers (rootAction)
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 3200000

variable {p : Place} {l : Layer} {I : Inputs} {h : Hash} {H G : Heap} {L M : Ledger}
  {s t u v b : MachineState} {k : ℕ} {qs rs : List Query}

def OffersAt (p : Place) (l : Layer) (s : MachineState) :=
  ∀ v, Preserved s v → permitted (SignerLog.Scan.TargetStages.addr (judgeIndex l) p)
    (query (parent l) v)

inductive Produced (l : Layer) (I : Inputs) : Heap → Prop
  | empty : Produced l I H₀
  | step {c : Config} {s : MachineState} (h : Hash) :
      Produced l I c.H → Live l I c s → c.phase ≠ .stopped → Produced l I (succ l I h c).H

theorem Produced.last {n : ℕ} (made : Produced l I H) (at0 : AtSeek l I H s)
    (shape : Shape l H none) (charge : SeekStop l I h (fun _ _ => True) ⟨H,.seek,L₀⟩ n) :
    Produced l I ((succ l I h)^[n] ⟨H,.seek,L₀⟩).H := by
  let D := detPhases (I := I) (h := h) (Offer := RootHit l I) (books_true l) (fun _ _ x => x)
  have init : D.Real ⟨H,.seek,L₀⟩ s := ⟨⟨at0,trivial,shape⟩,fun e => by cases e⟩
  exact (D.reach (fun c => Produced l I c.H)
    (fun _ _ r nd m => Produced.step h m r nd) (c := ⟨H,.seek,L₀⟩) (s := s)
      init made charge.early n le_rfl).1

def ValidTag (l : Layer) (I : Inputs) (h : Hash) : Option Heap → Prop
  | none => True
  | some G => Produced l I G ∧ Archive l I h G

def Together (p : Place) (l : Layer) (I : Inputs) (h : Hash) (H : Heap) (s : MachineState) :=
  ∃ tag qs t, ValidTag l I h tag ∧ FinishRun l I h H s tag qs t ∧ heapAllowed p l qs ∧
    ∀ b, AtSeek l I H b → Caller l I b → Side l s b →
      ∃ v, FinishRun l I h H b tag qs v

theorem allowJoin (a : heapAllowed p l qs) (b : heapAllowed p l rs) :
    heapAllowed p l (qs ++ rs) := by
  intro q mem
  exact (List.mem_append.mp mem).elim (a q) (b q)

theorem SearchSpan.hit (r : SearchSpan l I h G qs L M s t k) (one : G.active = 1) :
    RootHit l I G t := by
  rcases r.result with ⟨_,_,ne⟩|hit
  · exact (ne one).elim
  · exact hit

theorem together {H : Heap} {s : MachineState} (h : Hash) (tree : I.tree.toNat = treeNumber p l)
    (at0 : AtSeek l I H s) (cs : Caller l I s) (permit : OffersAt p l s)
    (shape : Shape l H none) (one : H.active = 1) (links : Links l H) (made : Produced l I H)
    (archive : Archive l I h H) :
    Together p l I h H s := by
  obtain ⟨n,charge,_⟩ := commonSeek (L := L₀) h (books_true l) at0 trivial shape one links
  let start : Config := ⟨H,.seek,L₀⟩
  let last := (succ l I h)^[n] start
  let qs := trail l I h start n
  have run (a : MachineState) (seek : AtSeek l I H a) (caller : Caller l I a) :
      ∃ t k, SearchSpan l I h last.H qs L₀ last.L a t k :=
    charge.realize (books_true l) trivial shape seek caller
  have cost : SearchCost l H last.H L₀ last.L := charge.cost
  have allow : heapAllowed p l qs := charge.allowed p tree
  obtain ⟨t,k,r⟩ := run s at0 cs
  by_cases active : last.H.active = 1
  case neg =>
    obtain ⟨v,done⟩ := r.fail cost active
    refine ⟨none,qs,v,trivial,done,allow,?_⟩
    intro b seek cb _
    obtain ⟨y,i,other⟩ := run b seek cb
    exact other.fail cost active
  have hit := r.hit active
  obtain ⟨u,v,j,act⟩ := rootAction h hit r.caller.env r.caller.pos
  let calls := qs ++ [query (parent l) t]
  have ok : heapAllowed p l calls := by
    apply allowJoin allow
    intro q mem
    have eq := List.mem_singleton.mp mem
    subst q
    exact permit t r.transfer.frame
  have lk : Links l last.H := charge.links
  have mine := (pairedTurn p lk hit hit act act (Side.refl l t)).2.1
  have peer (b : MachineState) (seek : AtSeek l I H b) (cb : Caller l I b) (sd : Side l s b) :
      ∃ y i c z m, SearchSpan l I h last.H qs L₀ last.L b y i ∧
        RootHit l I last.H y ∧ SignerLog.Scan.Offers.RootAction h l y c z m ∧
        query (parent l) t = query (parent l) y ∧ Response l I h c z (turn last.H v) ∧
        (turn last.H v = .more → Side l v z) := by
    obtain ⟨y,i,other⟩ := run b seek cb
    have rh := other.hit active
    obtain ⟨c,z,m,action⟩ := rootAction h rh other.caller.env other.caller.pos
    obtain ⟨eq,_,resp,nextSide⟩ := pairedTurn p lk hit rh act action (r.frame.side other.frame sd)
    exact ⟨y,i,c,z,m,other,rh,action,eq,resp,nextSide⟩
  have built : Produced l I last.H := made.last at0 shape charge
  have saved : Archive l I h last.H := archive.search at0 shape charge.early
  cases mode : turn last.H v with
  | done tag =>
    rw [mode] at mine
    have valid : ValidTag l I h tag := by
      unfold turn at mode
      split_ifs at mode <;> cases mode
      · exact trivial
      · exact ⟨built,saved⟩
    refine ⟨tag,calls,v,valid,r.finish cost active act mine,ok,?_⟩
    intro b seek cb sd
    obtain ⟨y,i,c,z,m,other,rh,action,eq,resp,_⟩ := peer b seek cb sd
    rw [mode] at resp
    unfold calls
    rw [eq]
    exact ⟨z,other.finish cost active action resp⟩
  | more =>
    rw [mode] at mine
    have first := r.repeatAt cost hit act mine
    have nextPermit : OffersAt p l v := fun w fr =>
      permit w (first.frame.trans fr)
    obtain ⟨tag,rs,w,valid,tail,allowTail,models⟩ := together h tree first.seek first.caller
      nextPermit hit.shape active lk built saved
    refine ⟨tag,calls ++ rs,w,valid,first.append tail,allowJoin ok allowTail,?_⟩
    intro b seek cb sd
    obtain ⟨y,i,c,z,m,other,rh,action,eq,resp,nextSide⟩ := peer b seek cb sd
    rw [mode] at resp
    have step := other.repeatAt cost rh action resp
    obtain ⟨w',tail'⟩ := models z step.seek step.caller (nextSide mode)
    unfold calls
    rw [eq]
    exact ⟨w',step.append tail'⟩
termination_by slots s
decreasing_by exact first.smaller
end
end Alias29.U2752.LogHeap.Logical.Traverse
