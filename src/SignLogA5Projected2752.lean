import SignLogA5Lower2752
import SignLogSelectedCells2752
import SignLogRetryZero2752
import SignLogMatchedReturns2752

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Attached.Route.LowerCall (Preserved)
open Alias29.U2752.LogHeap.Logical.Traverse (heapAllowed)
open Issue (Prefix TracePrefix)
open Alias29.U2752.LogHeap.Logical.Traverse (HeapRows)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv (Steps)
open Attached (Layer resultPC)
open Attached.Route (Report Picked HeadWord)
open Uniform2752.Reuse.Mask (Addr)
open Issue (Prefix TracePrefix)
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

end

section
open Attached (Layer)
open Attached.Route (Report)
open Issue (Prefix)
def LowerReturns (x : Paid) (d w : MachineState) (l : Layer) (y : ℕ)
    (u s : MachineState) : Prop :=
  Launch x d w → Entry x d w l y u s → ∀ f : Hash,
    ∃ t i qs, Prefix image f (stop l) s t i ∧ TracePrefix f (stop l) s t i qs ∧
      i + Retry.allowance x.p l ≤ reportSteps l ∧
      Report retryExtra x.p l s t ∧ Attached.Route.LowerCall.Preserved s t ∧ BankFrom x.old t ∧
      heapAllowed x.p l qs ∧ AlignedAt f x l y s t qs

/-- Separate the builder calls and the genuinely row-labelled tree/offer calls. -/
def LowerPacketSplit (x : Paid) (l : Layer) (s : MachineState) (f : Hash) (qs : List Query) : Prop :=
  ∃ (t : MachineState) (pre search : List Query),
    qs = pre ++ search ∧ Builder f l s t pre ∧ (∀ q ∈ pre, common q) ∧ HeapRows x.p l search

def LowerReturnsClassified (x : Paid) (d w : MachineState) (l : Layer) (y : ℕ)
    (u s : MachineState) : Prop :=
  Launch x d w → Entry x d w l y u s → ∀ f : Hash,
    ∃ t i qs, Prefix image f (stop l) s t i ∧ TracePrefix f (stop l) s t i qs ∧
      i + Retry.allowance x.p l ≤ reportSteps l ∧
      Report retryExtra x.p l s t ∧ Attached.Route.LowerCall.Preserved s t ∧ BankFrom x.old t ∧
      heapAllowed x.p l qs ∧ AlignedAt f x l y s t qs ∧ LowerPacketSplit x l s f qs

theorem LowerReturnsClassified.project {x : Paid} {d w u s : MachineState} {l : Layer} {y : ℕ}
    (run : LowerReturnsClassified x d w l y u s) : LowerReturns x d w l y u s := by
  intro launch entry f
  obtain ⟨t,i,qs,path,reads,cap,report,frame,bank,allowed,aligned,_⟩ := run launch entry f
  exact ⟨t,i,qs,path,reads,cap,report,frame,bank,allowed,aligned⟩

variable {x : Paid} {d w u s : MachineState} {l : Layer} {y : ℕ}

theorem reportsAtHash (out : LowerReturns x d w l y u s)
    (launch : Launch x d w) (entry : Entry x d w l y u s) (f : Hash) :
    Reports f x.v s l y x.p (baseAt x.p l) (chosenAt x.p l) (reportSteps l) := by
  obtain ⟨t,i,qs,path,_,cost,rep,_,_,_,both⟩ := out launch entry f
  apply reports_of_matched entry.req path rep cost
  rcases both with ⟨zero,b,j,pre,_,pc,status,cap⟩ | ⟨one,b,c,a,g,left,right,cells,_⟩
  · exact .inl ⟨zero,b,j,pre,pc,status,cap⟩
  · exact .inr ⟨one,b,c,a,g,qs,qs,left,right,fun _ h => h,cells⟩

theorem LowerReturns.product (out : LowerReturns x d w l y u s)
    (launch : Launch x d w) (entry : Entry x d w l y u s) : ProductAt x l y s := by
  obtain ⟨t,i,qs,path,reads,cost,rep,keep,top,allowed,both⟩ := out launch entry x.h
  exact productOfReturns entry path reads cost rep keep top allowed both
end

#print axioms LowerReturns.product
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
