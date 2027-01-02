import SignLogA5Lower2752
import SignLogSelectedCells2752
import SignLogRetryZero2752

/-! See SignLogA5Returns2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv (Steps)
open Alias29.U2752.Signer.Scan
open Attached (Layer resultPC)
open Attached.Route (Report Picked HeadWord)
open Attached.Route.LowerCall (Preserved)
open Alias29.U2752.LogHeap.Logical.Traverse (judgeIndex heapAllowed)
open Uniform2752.Reuse.Mask (Addr)
open Issue (Prefix TracePrefix)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

private theorem finishQuiet {h : Hash} {l : Layer} {a : Addr} {s t u v : MachineState}
    {i j k c : ℕ} {qs : List Query}
    (before : Prefix image h (stop l) s t i) (tr : TracePrefix h (stop l) s t i qs)
    (ok : ∀ q ∈ qs, permitted a q)
    (after : Prefix image h (stop l) t u j) (done : stop l u)
    (ordinary : Steps image t k c v) (endV : stop l v) (room : i+j ≤ CYCLE_LIMIT) :
    finished h (stop l) a s := by
  have tail : TracePrefix h (stop l) t u j [] := by
    intro n
    rw [TracePrefix.empty h ordinary endV,endpointCalls (.inl done)]
    rfl
  have both := tr.trans tail
  rw [List.append_nil] at both
  exact ⟨u,i+j,⟨before.trans after,qs,both,ok⟩,.inl done,room⟩

variable {x : Paid} {l : Layer} {y i : ℕ} {d w u s t : MachineState} {qs : List Query}

def AlignedAt (h : Hash) (x : Paid) (l : Layer) (y : ℕ) (s t : MachineState) (qs : List Query) : Prop :=
  (t.getReg .x10 = 0 ∧ ∃ b j,
    Prefix image h (stop l) (start x.v (baseAt x.p l) y l) b j ∧
    TracePrefix h (stop l) (start x.v (baseAt x.p l) y l) b j qs ∧
    b.pc = resultPC l ∧ b.getReg .x10 = 0 ∧ j+4 ≤ CYCLE_LIMIT) ∨
  (t.getReg .x10 = 1 ∧ ∃ b c a f,
    Selected h x.v l y (baseAt x.p l) (baseAt x.p l) b a qs ∧
    Selected h x.v l y (chosenAt x.p l) x.p c f qs ∧ SameCells l x.p c t f ∧ nextBank l t ∧
    ∃ pairs, Picked x.p l pairs t ∧ (sourceBounds x.p l t pairs ∧ SelectedUpper h l t ∧ ArchiveAt h x.p l s t) ∧
      PathWire.LowerSiblings x.p (Attached.lower l) pairs t)

def Aligned (x : Paid) (l : Layer) (y : ℕ) (s t : MachineState) (qs : List Query) : Prop :=
  AlignedAt x.h x l y s t qs

theorem productOfReturns_with {P : MachineState → List Query → Prop} (entry : Entry x d w l y u s)
    (path : Prefix image x.h (stop l) s t i) (reads : TracePrefix x.h (stop l) s t i qs)
    (room : i + Retry.allowance x.p l ≤ reportSteps l)
    (rep : Report retryExtra x.p l s t) (keep : Attached.Route.LowerCall.Preserved s t) (top : BankFrom x.old t)
    (allowed : heapAllowed x.p l qs) (both : Aligned x l y s t qs) (extra : P t qs) :
    ProductAt x l y s P := by
  have tab := keep.counts entry.counts
  rcases both with ⟨zero,b,j,pre,tr,pc,status,cap⟩ | ⟨one,b,c,a,f,left,right,cells,bank,bounds⟩
  · have fail := base_zero pre pc status cap
    have caller : b.pc = (lowerRow l).caller := pc.trans (by cases l <;> rfl)
    obtain ⟨v,steps,last,_,_⟩ := (lowerRow l).zero_return b caller status
    obtain ⟨z,post,back,_,_⟩ := (lowerRow l).stopped_zero x.h b caller status
    rw [show (lowerRow l).test = stop l by cases l <;> rfl] at post
    have endV : v.pc = missPC l := last.trans (by cases l <;> rfl)
    have endZ : z.pc = missPC l := back.trans (by cases l <;> rfl)
    refine ⟨finishQuiet pre tr allowed post (.inr (.inl endZ)) steps (.inr (.inl endV)) cap,
      t,i,qs,path,reads,allowed,room,rep,tab,top,⟨fun hit => (fail hit).elim,fun _ => zero⟩,extra,?_⟩
    intro hit
    exact absurd (zero.symm.trans hit) (by decide)
  · obtain ⟨j,pre,tr,cap⟩ := left.prefixRun
    obtain ⟨v,k,cycles,steps,_,_,out⟩ :=
      PathWindow.after_dispatch left.pathData left.back left.hit
    obtain ⟨z,n,walk,len,_⟩ := PathWindow.cut x.h left.pathData left.back left.hit
    change n ≤ Retry.allowance (baseAt x.p l) l at len
    refine ⟨finishQuiet pre tr allowed walk.path (.inl walk.pc) steps (.inl out.pc) (by omega),
      t,i,qs,path,reads,allowed,room,rep,tab,top,⟨?_,fun miss => (miss left.finish.1).elim⟩,extra,?_⟩
    · intro _
      refine ⟨one,?_,fun _ _ route _ => same_target entry.req rep one right
        (right.cells cells) route⟩
      rw [right.finish.2.1,left.finish.2.1]
      exact fun _ m => m
    · intro _
      refine ⟨bank,fun q lo hi => keep q (.inr (.inr (.inl (by omega)))),⟨?_,keep⟩,bounds⟩
      intro q hq
      unfold HeadWord at hq
      exact keep q (.inr (.inr (.inl (by omega))))

theorem productOfReturns (entry : Entry x d w l y u s)
    (path : Prefix image x.h (stop l) s t i) (reads : TracePrefix x.h (stop l) s t i qs)
    (room : i + Retry.allowance x.p l ≤ reportSteps l)
    (rep : Report retryExtra x.p l s t) (keep : Attached.Route.LowerCall.Preserved s t) (top : BankFrom x.old t)
    (allowed : heapAllowed x.p l qs) (both : Aligned x l y s t qs) :
    ProductAt x l y s :=
  productOfReturns_with entry path reads room rep keep top allowed both trivial

#print axioms AlignedAt
#print axioms productOfReturns_with
#print axioms productOfReturns
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
