import SignLogCapAssembly2752
import SignLogCapEntry2752
import SignLogCapHit2752

/-! See docs/reduction/SignLogCapComplete2752.md. -/
namespace Alias29.U2752.LogCap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.Contest
open SignerLog (image sub)
open Signer.Scan.Attached.Route (Request)
open Uniform2752.Digest (Mark)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

structure PaidRows (z tree : MachineState) (h : Hash) (mark : Mark)
    (low owner : Index) : Prop where
  start : ∀ i j t, Pay z tree h mark i j t →
    FixedSegment image h (LaunchHT2 z tree h mark i j) t 0 3075642
  searchRun : ∀ i j s fs old decoded p, ScanAt z tree h mark fs i j old →
    Uniform2752.GiveUp.Phys.selectPhys mark fs (h (SaltWire.index z h i)) = some p →
    Request extra old decoded p (2^25-(i+1)) (26-(j+1)) .ht2 s → HasCounts s → CountedRun h extra p .ht2 s
  middle : ∀ i j s, AtHT1 z tree h mark i j s →
    FixedSegment image h (fun u => low i j u ∨ Cut (Ready z tree h mark) (i+1) (j+1) u)
      s 2210764 695328043
  lower : ∀ i j s, low i j s →
    FixedSegment image h (fun u => owner i j u ∨ Cut (Ready z tree h mark) (i+1) (j+1) u)
      s 1866859 671974160
  last : ∀ i j s, owner i j s →
    FixedSegment image h (Cut (Ready z tree h mark) (i+1) (j+1)) s 2746229 688266438

def Components (h : Hash) (x : ShrincsGolf.Input sub.sizes .sign) : Prop :=
  let z := initialState sub .sign x
  ∃ tree mark low owner,
    FixedSegment image h (PackedTopBack z tree mark) (Signer.Entry.treeState z) 609051 4288985052 ∧
    PaidRows z tree h mark low owner

theorem Components.assembly {h : Hash} {x : ShrincsGolf.Input sub.sizes .sign}
    (d : Components h x) : Assembly h x := by
  obtain ⟨tree,mark,low,owner,top,paid⟩ := d
  refine ⟨tree,mark,entry (x := x) top,?_⟩
  intro i j t pay
  exact ⟨AtHT1 (initialState sub .sign x) tree h mark i j,low i j,owner i j,
    ht2_row (paid.start i j t pay) (paid.searchRun i j),
    paid.middle i j,paid.lower i j,paid.last i j⟩

theorem termination_of_components {A : Type} (key : KeyEvidence images2752 A)
    (paths : ∀ h (x : ShrincsGolf.Input sub.sizes .sign), Components h x) :
    images2752.Termination := by
  rw [← SignerLog.sub_eq]
  exact assembled key fun h x => (paths h x).assembly

#print axioms Components.assembly
#print axioms termination_of_components
end Alias29.U2752.LogCap
