import Uniform2752NonceMixedData

/-! Mixed seek at the first frame. See NonceMixedContext2752. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open ShrincsGolf RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Stores.Owner.Heap (beginAt width)
open Cache (Slot)
open Attached.Route (height)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

abbrev mixedMenu (a b : MachineState) : MenuRelation := fun h => MixedData h a b

instance mixedMoves (a b : MachineState) : MenuMoves (mixedMenu a b) :=
  ⟨fun d l r => MixedData.move d l r⟩

theorem mixedStart {x : Paid} {d w u z a b b₀ : MachineState} {y : ℕ}
    (f : Front x d w y u z a b₀) (rows : OrdinaryRows x a) (r : LocalSeek x.p y b)
    {input : ShrincsGolf.Input legacy2752.sizes .sign}
    (high : Stores.Menu.High (initialState legacy2752 .sign input) b) :
    SeekingFor (mixedMenu a b) x (beginAt a) (fun _ => 0)
      (∅ : Finset (Slot (height x.p))) a b 1 := by
  have l := f.vacant.1
  obtain ⟨v,ctrl⟩ := mixedReady f r
  have := width (height x.p)
  refine ⟨?_,le_rfl,by omega,l.root.pc,v.root.pc,l.root.ptr,v.root.ptr,
    .root,initialResting l v _⟩
  have first := r.start.choose_spec
  have cache := Cache.empty f.pair.first.ready.clear first.ready.clear
  have init := mixedInitial f r
  refine ⟨Origins.empty f rows,⟨empty init.frames cache,valuesEmpty _ _ _⟩,
    ⟨mixedDescriptors f r,mixedData f r high⟩,initialDirectory init _,l.heads,
    l.root.ready.active,v.root.ready.active,l.spacing,v.spacing,
    startControl f.pair.first,ctrl,
    first.ready.seek.twin.trans f.pair.first.ready.seek.twin.symm,?_⟩
  rw [f.fresh.1.1]
  decide

#print axioms mixedMoves
#print axioms mixedStart
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
