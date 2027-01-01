import SignLogCapReserveWitness2752
import SignLogCapMeterPrice2752
import SignLogCapLowerSupply2752
import SignLogCapWalkEntry2752
import Top2752KeygenTieFull

/-! Total termination (census 7.7, 7.7.3, 7.7.3.3).

`Reserve.termination_of_witness` needs, for every hash `h` and input `x`,
one tree and mark with the top segment, the counted lower supply and the
owner continuation. The top comes from `packed_metered` (7.7.3.1),
the lower supply from `lower_supply` for every tree and mark (7.7.3.2),
and the owner from `OwnerStart.owner` applied to the walk (7.7.3.3).

Hypotheses of `termination_of_walk`:
* `key` : the key evidence (census 7.7.1, discharged elsewhere by
  `KeygenTie.keyEvidence`).
* `walk` : census row 7.7.3.3.2, the owner walk at the tree and mark of
  the top segment. It is the only open step, proved by
  `OwnerWalk.walk_of_edges` once the local edges are supplied. -/
namespace Alias29.U2752.LogCap.Reserve
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open SignerLog (image sub)
open Uniform2752.Digest (Mark)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

/-- The owner walk for every slot, at a tree and mark whose top segment
    holds. This is census row 7.7.3.3.2. -/
def WalkAtTop (h : Hash) (x : ShrincsGolf.Input sub.sizes .sign) : Prop :=
  ∀ tree mark, FixedSegment image h (PackedTopBack (initialState sub .sign x) tree mark)
      (Signer.Entry.treeState (initialState sub .sign x)) 609051 7299987591 →
    ∀ i j, OwnerStart.Walk (initialState sub .sign x) tree h mark i j

/-- Census 7.7.3: one common tree and mark give the whole witness. -/
theorem witness_of_walk (h : Hash) (x : ShrincsGolf.Input sub.sizes .sign)
    (walk : WalkAtTop h x) : Witness h x := by
  obtain ⟨tree, mark, top⟩ := BootProof.packed_metered x.1 x.2 h
  refine ⟨tree, mark, top, fun i j l => ?_, fun i j => ?_⟩
  · exact SignerLog.Scan.Offers.lower_supply _ tree h mark i j l
  · exact OwnerStart.owner (walk tree mark top i j)

/-- Census 7.7: total termination on every hash and input. -/
theorem termination_of_walk {A : Type} (key : KeyEvidence images2752 A)
    (walk : ∀ h x, WalkAtTop h x) : sub.Termination :=
  termination_of_witness key fun h x => witness_of_walk h x (walk h x)

/-- CERT.8 assembly with the installed keygen evidence. -/
theorem images2752_termination_of_walk (walk : ∀ h x, WalkAtTop h x) :
    images2752.Termination :=
  termination_of_walk KeygenTie.keyEvidence walk

#print axioms witness_of_walk
#print axioms termination_of_walk
#print axioms images2752_termination_of_walk
end Alias29.U2752.LogCap.Reserve
