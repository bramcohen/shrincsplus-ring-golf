import SignLogCapCountedAssembly2752

/-! See docs/reduction/SignLogCapCountedPaid2752.md. -/
namespace Alias29.U2752.LogCap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open SignerLog (image sub)
open Signer.Scan.Attached (Layer)
open Uniform2752.Digest (Mark)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

variable {z tree : MachineState} {h : Hash} {mark : Mark} {i j : Nat} {l : Layer}

theorem CountedSupply.to_supply (body : CountedSupply z tree h mark i j l) :
    Supply z tree h mark i j l := by
  intro s fs old decoded p d sel req tab
  obtain ⟨t,rep,_,table,run⟩ := body s fs old decoded p d sel req tab
  exact ⟨t,rep,table,run⟩

theorem CountedPaths.paid (a : CountedPaths z tree h mark) :
    PaidRows z tree h mark (AtHT0 z tree h mark)
      (fun i j => Leave z tree h mark i j .ht0) := by
  refine ⟨a.launch,fun i j => (a.search i j .ht2).supply.to_supply,?_,?_,?_⟩
  · intro i j s start
    exact ht1_row start (a.search i j .ht1).supply.to_supply
  · intro i j s start
    exact (counted_row (l := .ht0) start (a.search i j .ht0).supply).weaken le_rfl (by decide)
  · intro i j s last
    obtain ⟨ring,table⟩ := ring_tables last
    exact a.owner i j s ring table

theorem counted_components {x : ShrincsGolf.Input sub.sizes .sign}
    (top : FixedSegment image h (PackedTopBack (initialState sub .sign x) tree mark)
      (Signer.Entry.treeState (initialState sub .sign x)) 609051 4288985052)
    (a : CountedPaths (initialState sub .sign x) tree h mark) : Components h x :=
  ⟨tree,mark,_,_,top,a.paid⟩

end Alias29.U2752.LogCap
