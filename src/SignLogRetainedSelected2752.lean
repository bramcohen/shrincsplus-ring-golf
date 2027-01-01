import SignLogRetainedSpine2752

/-! See SignLogRetainedSpine2752.md. -/
noncomputable section
namespace Alias29.U2752.LogHeap.Logical.Traverse
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Attached (Layer)
variable {l : Layer} {I : Inputs} {H G K : Heap} {s : MachineState} {h : Hash}
  {Offer : Heap → MachineState → Prop} {Inv : Heap → Ledger → Prop} {L : Ledger}
  {j k li ri : ℕ} {c : Config}
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (packCell mergeWords StoredTag)
open LowerFrames (count)
open Alias29.U2752.Signer.Scan
variable {t : MachineState} {a : Word} {tag : BitVec 32}
open Attached (lower)
open Attached.Route (Picked depth row)
open Uniform2752.Digest (Place)
variable {p : Place} {pairs : Lower.Pairs}

theorem Archive.selectedParent (arc : Archive l I h K) (hit : RootHit l I K s)
    (view : View s t) (pick : Picked p l pairs t) (hj : j < depth p l) :
    packCell t (Lower.chosen (lower l) (row p l) (j+1) pairs) =
      PathMerge.parent (h (TopHash.packet (mergeWords (hdr l (walk l (row p l) (j+1)))
        I.tree (packCell t (pairs j).1,packCell t (pairs j).2)))) := by
  have sl := (arc.level hit view pick (show j+1 ≤ depth p l from hj)).selected hj
  have int := (walk_internal l (routeBound p l) (by omega : 1 ≤ j+1) hj).2
  have eq := (arc.parent hit.real view sl int).1
  rw [pick.trail.next j hj] at eq
  exact eq

theorem Archive.selectedTags (arc : Archive l I h K) (hit : RootHit l I K s)
    (view : View s t) (pick : Picked p l pairs t) (lo : 1 ≤ j) (hj : j ≤ depth p l) :
    let M := LogHeap.modulus l (walk l (row p l) (j+1))
    ∃ b, StoredTag (packCell t (pairs j).1) M b ∧ StoredTag (packCell t (pairs j).2) M b := by
  obtain ⟨tag,left,right⟩ := arc.level hit view pick hj
  have int := (walk_internal l (routeBound p l) lo hj).2
  have even : count l / 2 % 2 = 0 := by cases l <;> decide
  have ws := walk_succ l (row p l) j
  let u := walk l (row p l) (j+1)
  have deep : 2*u+1 < count l / 2 := by unfold u; omega
  have x := arc.tagValue hit.real view left (show 2*u < count l / 2 by omega)
  have y := arc.tagValue hit.real view right deep
  rw [show 2*walk l (row p l) (j+1)/2 = u by unfold u; omega] at x
  rw [show (2*walk l (row p l) (j+1)+1)/2 = u by unfold u; omega] at y
  exact ⟨tag.toNat,x,y⟩

#print axioms Archive.selectedParent
#print axioms Archive.selectedTags
end Alias29.U2752.LogHeap.Logical.Traverse
end
