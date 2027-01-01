import SignLogA5OwnerCounters2752
import SignLogA5Clear2752
import SignLogA5Lower2752
import SignLogRingAfterClear2752

/-! Transport the live retry words to the first seek.
See SignLogA5Install2752.md and SignLogA5Rows2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height OutsideMenu)
open Stores.Owner.LogRows (Dispatched Beyond dispatch)
open Stores.Menu (Parameters)
open Attached.Route (Counter)
open RingRows.LogCharge (AtClear ExtraFrame)
open RowWindow (Charge)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000
variable {s u v t : MachineState} {d : Height}

theorem extraInstalled (first : AtSelect d s u) (second : Dispatched d u t) :
    ExtraFrame s t := by
  obtain ⟨w,tree,_,_,_,_,mem⟩ := second.tree
  intro q hq
  have ne : q ≠ 0x18f8 := by rintro rfl; exact absurd hq (by decide)
  refine Eq.trans ?_ ((mem q ne).trans (first.frame q (by unfold OutsideMenu; omega)))
  by_cases high : 0x800000 ≤ q.toNat
  · exact tree.high q high
  · exact tree.frame q ⟨by rintro rfl; exact absurd hq (by decide),by omega,by omega⟩
      (by unfold Beyond; omega)

def FreshCounters (s : MachineState) : Prop :=
  Stores.OwnerOffer.count s = 1150000 ∧ s.getMem 0x18f8 = 0

theorem seekHeaders (h : Hash) (a : Parameters s) (r : AtClear d.value.toNat s u) :
    ∃ t, Charge h u t 0 28099 ∧ SearchStart d s t ∧ KeptCopy u t ∧
      ExtraFrame u t ∧ FreshCounters t ∧ Stores.Owner.LogRows.JoinHeaders.Installed d t ∧
      ∃ i, Dry h u t i ∧ i ≤ 28099 := by
  have lim : d.count ≤ 64 := by cases d <;> decide
  have count : (u.getReg .x26).toNat = d.count := by rw [r.owners]; cases d <;> rfl
  obtain ⟨v,prep,pc,stack,mem,flags⟩ :=
    Stores.Owner.LogMenu.quietClear h r.pc (by cases d <;> decide) lim count
  have start : AtSelect d u v :=
    ⟨pc,stack.trans r.state,
     (mem 4376 (by unfold OutsideMenu; decide)).trans (BitVec.eq_of_toNat_eq r.height),flags,mem⟩
  obtain ⟨t,run,out⟩ := Stores.Owner.LogRows.dispatch start.pc start.stack start.depth
  have endpc : t.pc = d.seek := by
    obtain ⟨_,tree,_⟩ := out.tree
    exact tree.seek.pc
  have pre := Issue.OwnerExit.stopped h run (by rw [endpc]; cases d <;> decide)
  have both := prep.trans (Quiet.ofSteps run pre)
  have cost : 4+384*d.count+(d.total+390) ≤ 28099 := by cases d <;> decide
  have facts := Stores.Owner.LogRows.Counters.dispatchFacts start.pc start.stack start.depth run
  exact ⟨t,both.bill.weaken cost,search_start a ⟨u,r,start⟩ out,installed start out,
    extraInstalled start out,⟨facts.1,
      Stores.Owner.LogRows.Counters.dispatchPad out⟩,facts.2,_,both.dry,cost⟩

theorem seekQuiet (h : Hash) (a : Parameters s) (r : AtClear d.value.toNat s u) :
    ∃ t, Charge h u t 0 28099 ∧ SearchStart d s t ∧ KeptCopy u t ∧
      ExtraFrame u t ∧ FreshCounters t ∧ ∃ i, Dry h u t i ∧ i ≤ 28099 := by
  obtain ⟨t,bill,start,copy,extra,fresh,_,dry⟩ := seekHeaders h a r
  exact ⟨t,bill,start,copy,extra,fresh,dry⟩

theorem seekFrame (out : SearchStart d s t) (extra : ExtraFrame s t) : LowerFrame s t := by
  apply LowerFrame.of_full
  intro x hx
  rcases hx with retry|history|other|counter|fields
  · exact out.ready.retry x retry
  · exact out.ready.history x history
  · rcases other with (saved|seed|pack)|⟨i,hi,rfl⟩
    · apply out.storage
      unfold SavedPath.region at saved
      unfold RingRows.InputStorage RingRows.PathStorage RingRows.Storage
      omega
    · exact extra _ (by rcases seed with rfl|rfl <;> decide)
    · rcases pack.bounds with low|high
      · exact out.ready.fields x (by omega) (by omega)
      · apply out.storage
        unfold RingRows.InputStorage RingRows.PathStorage RingRows.Storage
        omega
    · apply extra
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      omega
  · simp only [Counter,List.mem_cons,List.not_mem_nil,or_false] at counter
    rcases counter with rfl|rfl|rfl|rfl|rfl <;>
      exact out.ready.saved _ (by decide) (by decide) (by decide)
  · rcases fields with data|data|rfl
    · exact out.ready.fields _ (by omega) (by omega)
    · exact out.ready.fields _ (by omega) (by omega)
    · exact out.ready.saved _ (by decide) (by decide) (by decide)

#print axioms extraInstalled
#print axioms seekHeaders
#print axioms seekQuiet
#print axioms seekFrame
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
