import SignLogCapLowerAdvance2752

namespace Alias29.U2752.LogHeap.Meter
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall (Again)
open Signer.Scan.Stores.UpperOffer (Snapshot Outside)
open Signer.Scan.Stores.UpperOffer.Callback (Away Unchanged)
open Uniform2752.Digest (Place)
open LowerFrames (seekPC)
open LogHeads.FreshDraw (RootState drawChild)
open TopSeek (first)
variable {l : Layer} {h : Hash} {p : Place} {s t u : MachineState} {step : ℕ}
    {x : Word} {q : Word × Word} {n : ℕ}

theorem ExceptRoot.linked (e : ExceptRoot s t) (a : Linked p l s n q) :
    Linked p l t n q := by
  apply a.frame
  intro z hz hi
  unfold Signer.Scan.Lower.Cell at hz
  apply e
  intro eq
  have num := congrArg BitVec.toNat eq
  rw [BitVec.toNat_add,show (16 : Word).toNat = 16 by rfl,Nat.mod_eq_of_lt (by omega),
    show (0x92058 : Word).toNat = 0x92058 by rfl] at num
  omega

theorem supplier_again (e : ExceptRoot s t) (go : Again h l t u) (step : ℕ) :
    first u (drawChild 0x92040 step) = first s (drawChild 0x92040 step) := by
  have atChild (w : Word) (a : w = 0x92080 ∨ w = 0x920c0) :
      u.getMem w = s.getMem w := by
    refine (go.done.frame _ ?_ ?_).trans (e _ ?_) <;> rcases a with rfl|rfl <;>
      (try simp only [Away,Outside,Unchanged]) <;> decide
  unfold first
  have child : drawChild 0x92040 step = 0x92080 ∨ drawChild 0x92040 step = 0x920c0 := by
    rcases show step%2 = 0 ∨ step%2 = 1 by omega with z|z <;>
      rw [drawChild,z] <;> decide
  rw [atChild _ child]

theorem resume_root (a : RootState s 0x92040 step)
    (root : s.getReg .x4 = 0x92040) (go : Again h l s t) :
    t.pc = seekPC l ∧ t.getReg .x4 = 0x92040 ∧ RootState t 0x92040 step := by
  obtain ⟨pc,mode⟩ := after_seek go a.lazyMode
  have eq (w : Word) (v : w = 0x92050 ∨ w = 0x92058) : t.getMem w = s.getMem w := by
    apply go.done.frame <;> rcases v with rfl|rfl <;> (try simp only [Away,Outside,Unchanged]) <;> decide
  refine ⟨pc.trans (by cases l <;> rfl),(congrArg Snapshot.node go.done.snapshot).trans root,
    a.layout,a.stepLt,(congrArg Snapshot.root go.done.snapshot).trans a.rootReg,mode,?_,?_⟩
  · change (extractWord32 (t.getMem 0x92050) 0).zeroExtend 64 = _
    rw [eq _ (.inl rfl)]
    exact a.leftPtr
  · change ((extractWord32 (t.getMem 0x92058) 0).zeroExtend 64).toNat = _
    rw [eq _ (.inr rfl)]
    exact a.stepVal
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route (depth)
open Signer.Scan.Attached.Route.LowerCall (Again Stop Transfer)
open Uniform2752.Digest (Place)
open LowerFrames (seekPC)
open LogHeads.FreshDraw (RootState drawChild)
open LogHeads.Scan (Suffix Held)
open TopSeek (first)
structure Sweep (p : Place) (l : Layer) (step j n k m : ℕ) (s : MachineState)
    (xs : List Word) (d : Word) : Prop where
  peer : ∃ ps ends, Resident l j n s ps ends
  draw : ∃ ps ends, Resident l k m s ps ends
  ctrl : s.getReg .x3 = 0xb2000
  base : first s (drawChild 0x92040 step) = lists l k
  lt : step/2 < m
  trail : ∀ x ∈ xs, Linked p l s (depth p l)
    (order (BitVec.ofNat 64 (step%2)) (record l k (step/2)) x)

structure Pending (p : Place) (l : Layer) (step j n k m : ℕ) (s : MachineState)
    (xs : List Word) (d : Word) : Prop extends Sweep p l step j n k m s xs d where
  pc : s.pc = seekPC l
  root : s.getReg .x4 = 0x92040
  state : RootState s 0x92040 step
  held : Held s (live l j n) xs d

variable {l : Layer} {h : Hash} {p : Place} {s t u : MachineState}
    {step j n k m : ℕ} {d y : Word} {xs : List Word}

theorem Sweep.hit (a : Sweep p l step j n k m s (y::xs) d)
    (r : OnScan l step s) (ptr : s.getReg .x20 = record l k (step/2))
    (suf : Suffix s (live l j n) (y::xs) d) :
    ∃ t cost, Steps SignerLog.image s cost cost t ∧ cost ≤ 19 ∧
      Transfer s t ∧ t.getMem 0x18f8 = s.getMem 0x18f8 ∧ Stop p l t ∧
      ExceptRoot s t ∧ (∀ z : Reg, z ∉ .x1 :: TopSeek.scratch → t.getReg z = s.getReg z) ∧
      ∀ h u, Again h l t u → Pending p l step j n k m u xs d := by
  obtain ⟨ps,ends,left⟩ := a.peer
  obtain ⟨qs,rest,right⟩ := a.draw
  obtain ⟨t,c,run,cost,out,st,b1,b2,held,_,regs⟩ := r.hit a.ctrl left right suf
  have path := a.trail y (List.mem_cons_self ..)
  rw [← r.side,← ptr] at path
  have source := room_live right.valid right.size ⟨step/2,a.lt,ptr⟩
  have partner := room_live left.valid left.size (suf.used y (List.mem_cons_self ..))
  have stop := out.stop (source.entry right.valid) (partner.entry left.valid) path
  have e : ExceptRoot s t := out.frame
  refine ⟨t,c,run,cost,out.transfer.1,out.transfer.2,stop,e,?_,?_⟩
  · intro z hz
    exact regs z (by cases z <;> first | exact absurd hz (by decide) | decide)
  intro h u go
  obtain ⟨pc,root,state⟩ := resume_root st out.root go
  refine ⟨⟨⟨ps,ends,b1.resume go⟩,⟨qs,rest,b2.resume go⟩,go.next.ctrl,
    (supplier_again e go step).trans a.base,a.lt,?_⟩,pc,root,state,
    after_suffix go out.root left.valid left.size held⟩
  intro x hx
  exact (e.linked (a.trail x (List.mem_cons_of_mem _ hx))).resume go
end

section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall (Again Stop Transfer)
open Uniform2752.Digest (Place)
open LowerFrames (seekPC)
open LogHeads.FreshDraw (RootFresh)
open LogHeads.Scan (Suffix)
open TopSeek (first Kept)
variable {l : Layer} {p : Place} {s t u : MachineState}
    {step j n k m : ℕ} {d y : Word} {xs : List Word}

theorem Pending.ready (a : Pending p l step j n k m s xs d) :
    ∃ t, Steps SignerLog.image s 19 19 t ∧ Kept s t ∧ OnScan l step t ∧
      t.getReg .x20 = record l k (step/2) ∧ Sweep p l step j n k m t xs d ∧
      Suffix t (live l j n) xs d := by
  obtain ⟨ps,ends,left⟩ := a.peer
  obtain ⟨qs,rest,right⟩ := a.draw
  obtain ⟨t,run,keep,scan,ptr,lft,rgt,tail⟩ :=
    reload left right a.pc a.state a.root a.held a.base a.lt
  have e : ExceptRoot s t := fun w _ => congrFun keep.mem w
  refine ⟨t,run,keep,scan,ptr,⟨⟨ps,ends,lft⟩,⟨qs,rest,rgt⟩,
    (keep.regs .x3 (by decide)).trans a.ctrl,?_,a.lt,
    fun x hx => e.linked (a.trail x hx)⟩,tail.toSuffix⟩
  simp only [first,MachineState.getMem,keep.mem]
  exact a.base

theorem prepend (keep : Kept s t) (tr : Transfer t u) :
    Transfer s u :=
  ⟨tr.base.trans (keep.regs .x2 (by decide)), tr.saved.trans (congrFun keep.mem _),
    tr.count.trans (congrFun keep.mem _),fun x hx => (tr.frame x hx).trans (congrFun keep.mem _)⟩

theorem Pending.offer (a : Pending p l step j n k m s (y::xs) d) :
    ∃ t cost, Steps SignerLog.image s cost cost t ∧ cost ≤ 38 ∧
      Transfer s t ∧ t.getMem 0x18f8 = s.getMem 0x18f8 ∧ Stop p l t ∧
      ExceptRoot s t ∧ (∀ z : Reg, z ∉ .x1 :: TopSeek.scratch → t.getReg z = s.getReg z) ∧
      ∀ h u, Again h l t u → Pending p l step j n k m u xs d := by
  obtain ⟨v,run,keep,scan,ptr,start,suf⟩ := a.ready
  obtain ⟨t,c,back,cost,tr,pad,stop,e,regs,again⟩ := start.hit scan ptr suf
  exact ⟨t,_,run.trans back,by omega,prepend keep tr,pad.trans (congrFun keep.mem _),stop,
    fun w hw => (e w hw).trans (congrFun keep.mem _),
    fun z hz => (regs z hz).trans (keep.regs z (fun h => hz (List.mem_cons_of_mem _ h))),again⟩

theorem Pending.advance (a : Pending p l step j n k m s [] d) (small : step+1 < 2^32) :
    ∃ t cost, Steps SignerLog.image s cost cost t ∧ cost ≤ 37 ∧ t.pc = seekPC l ∧
      RootFresh t 0x92040 (step+1) ∧ (∃ ps ends, Resident l j n t ps ends) ∧
      (∃ qs rest, Resident l k m t qs rest) ∧ ExceptRoot s t ∧
      Transfer s t ∧ t.getMem 0x18f8 = s.getMem 0x18f8 ∧
      ∀ z : Reg, z ∉ .x1 :: TopSeek.scratch → t.getReg z = s.getReg z := by
  obtain ⟨v,run,keep,scan,_,start,suf⟩ := a.ready
  obtain ⟨ps,ends,left⟩ := start.peer
  obtain ⟨qs,rest,right⟩ := start.draw
  obtain ⟨t,c,back,cost,pc,fresh,lft,rgt,e,tr,pad,regs⟩ :=
    scan.advance small left right suf
  refine ⟨t,_,run.trans back,by omega,pc,fresh,⟨ps,ends,lft⟩,⟨qs,rest,rgt⟩,
    fun w hw => (e w hw).trans (congrFun keep.mem _),prepend keep tr,
    pad.trans (congrFun keep.mem _),?_⟩
  intro z hz
  exact (regs z hz).trans (keep.regs z (fun h => hz (List.mem_cons_of_mem _ h)))
end

end Alias29.U2752.LogHeap.Meter
