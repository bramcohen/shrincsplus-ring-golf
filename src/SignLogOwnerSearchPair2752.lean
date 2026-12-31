import SignLogOwnerPairedFrames2752
import SignLogRingTwinSearch2752

/-! Initialize a paired owner inventory from the two charged searches.
See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Alias29.Contest.SaltWire (Salt)
open Uniform2752.Digest (Place)
open Stores.Owner (Height framePtr)
open Stores.Owner.Heap (PairedInventory headPtr)
open Stores.Owner.LogRows (Ready alike paired heads_zero)
open Attached.Route (height)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1700000

variable {h : Hash} {d : Height} {p : Place} {s t u v : MachineState} {sa : Salt} {a : BitVec 256}

theorem SearchStart.installed (r : SearchStart d s u) :
    ∃ w, Ready d w u ∧ u.getMem 0x2008 = u.getMem 4320 := by
  obtain ⟨_,_,dispatch⟩ := r.tree
  obtain ⟨w,run,_⟩ := dispatch.tree
  exact ⟨w,run,run.posCopy.trans (run.position.symm.trans (r.ready.position.trans
    (r.ready.fields 4320 (by decide) (by decide)).symm))⟩

structure InitialPair (d : Height) (u v : MachineState) : Prop where
  frames : PairedInventory d (fun _ => 0) u v
  limits : ∀ j, 1 ≤ j → j < 2*d.count → headPtr v j = headPtr u j
  divisors : ∀ j, 1 ≤ j → j < d.count →
    TopSeek.word v (framePtr j) 12 = TopSeek.word u (framePtr j) 12
  cursors : ∀ j, 1 ≤ j → j < 2*d.count →
    u.getMem (framePtr j+24) = 0 ∧ v.getMem (framePtr j+24) = 0
  heads : ∀ j, j = 2 ∨ j = 3 → ∀ i, i < 64 →
    u.getMem (LogHeads.slot (headPtr u j) i) = 0 ∧ v.getMem (LogHeads.slot (headPtr v j) i) = 0
  position : v.getMem 0x100008 = u.getMem 0x100008
  packet : v.getMem 0x2008 = u.getMem 0x2008

theorem SearchStart.pair (first : SearchStart d s u) (second : SearchStart d t v)
    (pos : v.getMem 4320 = u.getMem 4320) : InitialPair d u v := by
  obtain ⟨_,l,x⟩ := first.installed
  obtain ⟨_,r,y⟩ := second.installed
  have packet := y.trans (pos.trans x.symm)
  refine ⟨paired l r,fun _ lo hi => (alike l r lo hi).limit,?_,?_,?_,?_,packet⟩
  · intro j lo hi
    exact congrArg (BitVec.zeroExtend 64)
      ((r.innerAt j lo hi).modulus.trans (l.innerAt j lo hi).modulus.symm)
  · intro j lo hi
    have f := alike l r lo hi
    exact ⟨f.zero,f.other⟩
  · intro j hj i hi
    exact ⟨heads_zero l i hi j hj,heads_zero r i hi j hj⟩
  · exact r.position.trans (r.posCopy.symm.trans (packet.trans (l.posCopy.trans l.position.symm)))

theorem ComparedSearch.initial (run : ComparedSearch h p a sa s t u v) :
    InitialPair (height p) u v := by
  exact run.first.pair run.second run.offer.pos

#print axioms SearchStart.pair
#print axioms SearchStart.installed
#print axioms ComparedSearch.initial
end Alias29.U2752.SignerLog.Scan.TargetStages
