import SignLogA5ReachVacant2752
import SignLogA5Descend2752

/-! The physical diagonal starts without a normalized partner. See A5Reach2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.Signer.Scan
open Alias29.U2752.LogCap (FirstSeek)
open Stores.Owner (Height)
open Stores.Owner.Heap (width beginAt)
open Stores.Owner.LogRows (alike paired heads_zero)
open Attached.Route (height Ring)
open Cache (Slot)
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {h : Height} {s t old d : MachineState} {n k : ℕ} {p : Place}

theorem diagonalPair (a : SearchStart h s t) : InitialPair h t t := by
  obtain ⟨_,ready,_⟩ := a.installed
  refine ⟨paired ready ready,fun _ _ _ => rfl,fun _ _ _ => rfl,?_,?_,rfl,rfl⟩
  · intro j lo hi
    have eq := (alike ready ready lo hi).zero
    exact ⟨eq,eq⟩
  · intro j hj i hi
    have eq := heads_zero ready i hi j hj
    exact ⟨eq,eq⟩

theorem physicalOffer (a : FirstSeek p s t) (ring : Ring LogCap.extra old d p n k s) :
    OfferAt p t := by
  constructor
  · rw [a.start.ready.fields 4328 (by decide) (by decide),
      ring.fields 4328 (by unfold Attached.Route.Fields; decide),ring.coords.first,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := p.1.isLt; omega)]
  · rw [a.start.ready.fields 4320 (by decide) (by decide),
      ring.fields 4320 (.inl (by decide)),SignerLog.Scan.packed_pos ring.coords,
      SignerLog.Keys.pos,Packets.pos]
    omega

theorem diagonalSeek {x : Paid} (a : FirstSeek x.p s t)
    (ring : Ring LogCap.extra old d x.p n k s) :
    Seeking x (beginAt t) (fun _ => 0) (∅ : Finset (Slot (height x.p))) t t 1 := by
  have pair := diagonalPair a.start
  have l := a.emptyHeap
  have cache := Cache.empty a.start.ready.clear a.start.ready.clear
  have fixed := firstFixed a.start a.headers (physicalOffer a ring)
  have desc : Descriptors (height x.p) x.p t t :=
    ⟨fixed,fixed,fun _ _ _ => rfl,rootAt a.start,fun _ _ _ => rfl⟩
  have data : MenuData (height x.p) t t :=
    ⟨fun _ _ _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩
  have ctrl := startControl (x := x) a.start
  have more : Stores.OwnerOffer.count t ≠ 0 := by rw [a.fresh.1]; decide
  have := width (height x.p)
  exact ⟨⟨⟨empty pair.frames cache,valuesEmpty _ _ _⟩,⟨desc,data⟩,initialDirectory pair _,
    l.heads,l.root.ready.active,l.root.ready.active,l.spacing,l.spacing,ctrl,ctrl,rfl,more⟩,
    le_rfl,by omega,l.root.pc,l.root.pc,l.root.ptr,l.root.ptr,.root,initialResting l l _⟩

#print axioms diagonalPair
#print axioms physicalOffer
#print axioms diagonalSeek
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
