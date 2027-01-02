import SignLogA5HeadWrite2752

/-! Direct owner misses and capacity exits. See SignLogA5OwnerRank2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.U2752.Signer.Scan
open Alias29.U2752.LogCap.OwnerPass (suffix suffix_old suffix_new retryOfBack)
open Stores.OwnerOffer (Tree miss_return)
open Stores.OwnerOffer.Callback (Back)
open Attached.Route (height)
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

structure MissSite (l : Tree) (s : MachineState) : Prop where
  pc : s.pc = l.pc 55
  ctrl : s.getReg .x3 = 0x100000
  link : s.getMem 0x100000 = l.link
  stack : s.getReg .x2 = 0x18d0

variable {l : Tree} {s t : MachineState} {L R : ℕ}

theorem MissSite.dry (f : MissSite l s) (h : Hash) :
    ∃ u, Dry h s u 3 ∧ Back l u 0 ∧ u.getReg .x2 = 0x18d0 ∧ u.mem = s.mem := by
  obtain ⟨u,run,pc,zero,sp,_,mem⟩ := miss_return f.pc f.ctrl f.link
  have ok : Walk.ownerCheck (suffix l) 3 s.pc := by rw [f.pc]; cases l <;> decide +kernel
  have steps := Walk.ownerSteps (suffix_old l) (suffix_new l) ok run le_rfl
  have pre := Issue.OwnerExit.stopped h steps (by rw [pc]; cases l <;> decide)
  exact ⟨u,drySteps pre steps,⟨pc,zero⟩,sp.trans f.stack,mem⟩

theorem heapMiss {P : MachineState → Prop} (h : Hash) (p : Place) (left : MissSite l s) (right : MissSite l t)
    (ml : 7 ≤ L) (mr : 7 ≤ R) : pairBudgetFor P h p s t L R := by
  obtain ⟨u,dry,back,sp,mem⟩ := left.dry h
  obtain ⟨v,path,other,_,_⟩ := right.dry h
  have f : HeapOnly s u := fun q _ => congrFun mem q
  exact ⟨u,v,3,3,⟨dry.1,[],dry.2,by simp⟩,⟨path.1,[],path.2,by simp⟩,
    .inr ⟨49,49,retryOfBack back,retryOfBack other,sp,f.stable.region.lower,
      f.stable.quiet.tables,f.stable.kept,ml,mr⟩⟩

theorem MissSite.blockRun {P : MachineState → Prop} (left : MissSite l s)
    (h : Hash) (p : Place) : OwnerBlockRun P h p s 0 := by
  obtain ⟨u,dry,back,sp,mem⟩ := left.dry h
  have f : HeapOnly s u := fun q _ => congrFun mem q
  exact ⟨u,3,0,GoodBlocks.dry dry.1 dry.2,le_rfl,
    .inr ⟨49,retryOfBack back,sp,f.stable.region.lower,f.stable.quiet.tables,f.stable.kept⟩⟩

theorem Paid.missPC (x : Paid) : (height x.p).miss = x.caller.pc 55 := by
  unfold height Paid.caller PathWire.owner PathWire.profile Stores.profileNumber
  by_cases a : x.p.2.1.val < 960 <;> by_cases b : x.p.2.2.2.val < 312 <;>
    simp only [a,b,if_true,if_false] <;> rfl

theorem fullWalk (h : Hash) (p : Place) {d : Stores.Owner.Height}
    (a : s.pc = d.seek+600) (b : t.pc = d.seek+600) :
    OwnerWalk h p s t (s.setPC d.miss) (t.setPC d.miss) 1 := by
  have unchanged (u : MachineState) : HeapOnly u (u.setPC d.miss) := fun _ _ => rfl
  exact OwnerWalk.ordinary h p (unchanged s).stable (unchanged t).stable
    (Stores.Owner.LogRows.full_exit a) (Stores.Owner.LogRows.full_exit b) le_rfl le_rfl
    (by change ¬ Direct.inside Issue.OwnerExit.windows d.miss; cases d <;> decide) rfl

#print axioms MissSite.dry
#print axioms heapMiss
#print axioms Paid.missPC
#print axioms fullWalk
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
