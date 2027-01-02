import SignLogCapLowerSweepResume2752

namespace Alias29.U2752.LogHeap.Meter
open ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route (depth)
open Uniform2752.Digest (Place)
open LowerFrames (seekPC)
open LogHeads.FreshDraw (RootState drawChild peerChild child_return_fresh_scan)
open LogHeads.Append (pointer)
open LogHeads.Scan (Suffix saved firstSlot label)
open TopSeek (loc first Kept)
structure ChildBack (p : Place) (l : Layer) (step j n k m : ℕ) (s : MachineState)
    (i : Fin 128) : Prop where
  pc : s.pc = loc (seekPC l) 18
  ctrl : s.getReg .x3 = 0xb2000
  state : RootState s 0x92040 step
  zero : TopSeek.word s 0x92040 28 = 0
  child : s.getReg .x4 = drawChild 0x92040 step
  link : TopSeek.word s (drawChild 0x92040 step) 20 = 0x92040
  base : first s (drawChild 0x92040 step) = lists l k
  limit : pointer s (peerChild 0x92040 step + 8) = heads l j
  lt : step/2 < m
  tag : pointer s (record l k (step/2) + 24) = BitVec.ofNat 64 i.val
  trail : ∀ x, live l j n x → Linked p l s (depth p l)
    (order (BitVec.ofNat 64 (step%2)) (record l k (step/2)) x)

variable {l : Layer} {p : Place} {s t : MachineState} {step j n k m : ℕ}
    {ps qs : Fin 128 → List Word} {ends rest : Fin 128 → Word} {i : Fin 128}

theorem peer_valid (step : ℕ) : accessValid (peerChild 0x92040 step + 8) 4 = true := by
  rcases show step%2 = 0 ∨ step%2 = 1 by omega with z|z <;> rw [peerChild,z] <;> decide

theorem ChildBack.start (a : ChildBack p l step j n k m s i)
    (left : Resident l j n s ps ends) (right : Resident l k m s qs rest) :
    ∃ t, Steps SignerLog.image s 15 15 t ∧ Kept s t ∧ OnScan l step t ∧
      t.getReg .x20 = record l k (step/2) ∧ Sweep p l step j n k m t (ps i) (ends i) ∧
      Suffix t (live l j n) (ps i) (ends i) ∧ (ps i).length ≤ n := by
  obtain ⟨t,run,here,st,draw,peer,ix,side,_,ptr,keep⟩ :=
    child_return_fresh_scan (lower_window l) a.pc a.state a.zero a.child a.link
  rw [a.base] at ptr
  have recEq : t.getReg .x20 = record l k (step/2) := ptr
  have zero : saved t = 0 := (read_cursor st.atRootReg).symm.trans st.curZero
  have same (x : Word) : pointer t x = pointer s x := by
    simp only [pointer,WordMem.getWord32_eq,MachineState.getMem,keep.mem]
  have slot : firstSlot t = head l j i := by
    rw [firstSlot,label,peer,recEq,same,same,a.limit,a.tag]
    rfl
  have b := left.mem keep.mem
  have e : ExceptRoot s t := fun x _ => congrFun keep.mem x
  refine ⟨t,run,keep,⟨here.trans (by cases l <;> rfl),st.toRootState,st.atRootReg,
    draw,peer,ix,side,?_,?_⟩,recEq,⟨⟨ps,ends,b⟩,⟨qs,rest,right.mem keep.mem⟩,
    (keep.regs .x3 (by decide)).trans a.ctrl,?_,a.lt,?_⟩,b.begin i zero slot⟩
  · exact (room_live right.valid right.size ⟨step/2,a.lt,recEq⟩).tag right.valid
  · intro _
    rw [peer]
    exact peer_valid step
  · simp only [first,MachineState.getMem,keep.mem]
    exact a.base
  · intro x hx
    exact e.linked (a.trail x (left.bank.used i x hx))
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall (Again Stop Transfer)
open Uniform2752.Digest (Place)
open LowerFrames (seekPC)
open LogHeads.FreshDraw (RootFresh)
structure ToRoot (l : Layer) (step j n k m : ℕ) (t : MachineState) : Prop where
  pc : t.pc = seekPC l
  root : RootFresh t 0x92040 (step+1)
  peer : ∃ ps ends, Resident l j n t ps ends
  draw : ∃ qs rest, Resident l k m t qs rest

def Cycle (p : Place) (l : Layer) (step j n k m : ℕ) (s : MachineState)
    (xs : List Word) (d : Word) (cap : ℕ) : Prop :=
  ∃ t cost, Steps SignerLog.image s cost cost t ∧ cost ≤ cap ∧
    Transfer s t ∧ t.getMem 0x18f8 = s.getMem 0x18f8 ∧ ExceptRoot s t ∧
    (∀ z : Reg, z ∉ .x1 :: TopSeek.scratch → t.getReg z = s.getReg z) ∧
    ((xs = [] ∧ cost+1 ≤ cap ∧ ToRoot l step j n k m t) ∨
      (xs ≠ [] ∧ Stop p l t ∧ ∀ h u, Again h l t u →
        Pending p l step j n k m u xs.tail d))

variable {l : Layer} {p : Place} {s : MachineState} {step j n k m : ℕ}
    {ps qs : Fin 128 → List Word} {ends rest : Fin 128 → Word} {i : Fin 128}
    {xs : List Word} {d : Word}

theorem Pending.cycle (a : Pending p l step j n k m s xs d) (small : step+1 < 2^32) :
    Cycle p l step j n k m s xs d 38 := by
  cases xs with
  | nil =>
    obtain ⟨t,c,run,cost,pc,root,b1,b2,e,tr,pad,regs⟩ := a.advance small
    exact ⟨t,c,run,by omega,tr,pad,e,regs,.inl ⟨rfl,by omega,pc,root,b1,b2⟩⟩
  | cons x ys =>
    obtain ⟨t,c,run,cost,tr,pad,stop,e,regs,again⟩ := a.offer
    exact ⟨t,c,run,cost,tr,pad,e,regs,.inr ⟨by simp,stop,again⟩⟩

theorem ChildBack.cycle (a : ChildBack p l step j n k m s i)
    (left : Resident l j n s ps ends) (right : Resident l k m s qs rest)
    (small : step+1 < 2^32) :
    Cycle p l step j n k m s (ps i) (ends i) 34 := by
  obtain ⟨v,front,keep,scan,ptr,start,suf,_⟩ := a.start left right
  cases eq : ps i with
  | nil =>
    rw [eq] at suf
    obtain ⟨t,c,run,cost,pc,root,b1,b2,e,tr,pad,regs⟩ :=
      scan.advance small (left.mem keep.mem) (right.mem keep.mem) suf
    exact ⟨t,_,front.trans run,by omega,prepend keep tr,pad.trans (congrFun keep.mem _),
      fun x hx => (e x hx).trans (congrFun keep.mem _),
      fun z hz => (regs z hz).trans (keep.regs z (fun h => hz (List.mem_cons_of_mem _ h))),
      .inl ⟨rfl,by omega,pc,root,⟨ps,ends,b1⟩,⟨qs,rest,b2⟩⟩⟩
  | cons x ys =>
    rw [eq] at suf start
    obtain ⟨t,c,run,cost,tr,pad,stop,e,regs,again⟩ := start.hit scan ptr suf
    exact ⟨t,_,front.trans run,by omega,prepend keep tr,pad.trans (congrFun keep.mem _),
      fun x hx => (e x hx).trans (congrFun keep.mem _),
      fun z hz => (regs z hz).trans (keep.regs z (fun h => hz (List.mem_cons_of_mem _ h))),
      .inr ⟨by simp,stop,again⟩⟩
end

end Alias29.U2752.LogHeap.Meter
