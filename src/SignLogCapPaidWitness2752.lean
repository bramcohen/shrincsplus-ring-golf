import SignLogIndexedLaunch2752
import SignLogCapCountRows2752

/-! The fixed witnesses in docs/reduction/LogCapWitness2752.md.
Keep the actual decoder run through all three successful lower handoffs. -/
namespace Alias29.U2752.LogCap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest Alias29.SignRetry
open SignerLog (image sub)
open SignerLog.Scan (ht3_run legacy_initial)
open Signer.Scan (Paying allCounts)
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route (Request Following Ring)
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000
attribute [local irreducible] SaltWire.index SaltWire.hide

variable {z tree old t d u : MachineState} {h : Hash} {mark : Mark}
    {fs : History Place} {i j : ℕ} {p : Place} {l : Layer}

/-- Opening the paid launch, with the same decoded state in Steps and Request. -/
theorem launch_with_decode (x : ShrincsGolf.Input sub.sizes .sign)
    (init : z = initialState sub .sign x)
    (a : ScanAt z tree h mark fs i j old)
    (sel : Uniform2752.GiveUp.Phys.selectPhys mark fs (h (SaltWire.index z h i)) = some p)
    (pay : Paying old t i (h (SaltWire.index z h i)) p) :
    ∃ v w k c, Steps image t 310 424 v ∧ Steps image v k c w ∧ c ≤ 5634 ∧
      Request extra old v p (2^25-(i+1)) (26-(j+1)) .ht2 w ∧ Tables w := by
  obtain ⟨v,decode,hit⟩ := a.attached sel pay
  obtain ⟨w,k,c,walk,_,cost,out,path⟩ :=
    ht3_run hit a.carry.path.children a.carry.path.table.top
  refine ⟨v,w,k,c,decode,walk,cost,
    a.initial_request x (init.trans (legacy_initial x)) pay decode hit out path,?_⟩
  exact allCounts.preserve a.carry.counts fun q hq =>
    ht2_counts_word hit out q hq.bounds.1 hq.bounds.2

theorem row_with_decode (a : ScanAt z tree h mark fs i j old)
    (sel : Uniform2752.GiveUp.Phys.selectPhys mark fs (h (SaltWire.index z h i)) = some p)
    (req : Request extra old d p (2^25-(i+1)) (26-(j+1)) l u)
    (tab : Tables u) (body : CountedSupply z tree h mark i j l) :
    FixedSegment image h (fun v =>
      (Following extra old d p (2^25-(i+1)) (26-(j+1)) l v ∧ Tables v) ∨
      Cut (Ready z tree h mark) (i+1) (j+1) v) u
      (rowCost l).1 ((rowCost l).2 - 3082492 + handoffCost l) := by
  obtain ⟨v,rep,_,table,run⟩ := body u fs old d p a sel req tab
  refine run.bind (b' := 0) (o' := handoffCost l) ?_
  intro w eq
  cases eq
  exact counted_exit a req rep table

/-- The owner gets the exact Paying state and its decode even when the lower
    rows are available only through the counted supply interface. -/
def OwnerWithDecode (z tree : MachineState) (h : Hash) (mark : Mark) (i j : ℕ) : Prop :=
  ∀ fs old t d p u, ScanAt z tree h mark fs i j old →
    Uniform2752.GiveUp.Phys.selectPhys mark fs (h (SaltWire.index z h i)) = some p →
    Paying old t i (h (SaltWire.index z h i)) p → Steps image t 310 424 d →
    Ring extra old d p (2^25-(i+1)) (26-(j+1)) u → Tables u →
    FixedSegment image h (Cut (Ready z tree h mark) (i+1) (j+1)) u 2746229 688266438

theorem Pay.rows_with_decode (x : ShrincsGolf.Input sub.sizes .sign)
    (init : z = initialState sub .sign x) (start : Pay z tree h mark i j t)
    (parts : ∀ l, CountedSupply z tree h mark i j l)
    (owner : OwnerWithDecode z tree h mark i j) :
    Rows image h (Cut (Ready z tree h mark) (i+1) (j+1)) t := by
  obtain ⟨fs,old,p,a,sel,pay⟩ := start
  obtain ⟨d,w,k,c,decode,walk,cost,req,tab⟩ := launch_with_decode x init a sel pay
  let mid := fun v => Request extra old d p (2^25-(i+1)) (26-(j+1)) .ht1 v ∧ Tables v
  let low := fun v => Request extra old d p (2^25-(i+1)) (26-(j+1)) .ht0 v ∧ Tables v
  let last := fun v => Ring extra old d p (2^25-(i+1)) (26-(j+1)) v ∧ Tables v
  refine ⟨mid,low,last,?_,?_,?_,?_⟩
  · have run := row_with_decode a sel req tab (parts .ht2)
    have cap : 424 + c + 715253559 ≤ 718329201 := by omega
    exact (FixedSegment.steps (decode.trans walk) run).weaken le_rfl cap
  · intro v atMid
    exact (row_with_decode a sel atMid.1 atMid.2 (parts .ht1)).weaken le_rfl (by decide)
  · intro v atLow
    exact (row_with_decode a sel atLow.1 atLow.2 (parts .ht0)).weaken le_rfl (by decide)
  · intro v atRing
    exact owner fs old t d p v a sel pay decode atRing.1 atRing.2

#print axioms launch_with_decode
#print axioms row_with_decode
#print axioms Pay.rows_with_decode
end Alias29.U2752.LogCap
