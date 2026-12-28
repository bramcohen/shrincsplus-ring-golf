import Uniform2752JoinCreditShort

/-! Count matches at the remaining physical addresses, using the stored label of each normalized child cell. -/

namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch.Recovery
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Digest (Place)
open Stores.UpperOffer (Entry Pair regs Snapshot)
open LowerFrames (seekPC)
open TopSeek (loc Span)
open LowerSeek (matchedIndex)
open TopCombine (Kept Valid Row Outer leftMore rightMore pointed)
open TopBatch (w read small)
open RingRows (Run)
open JoinSweep (Plan vector normalized rootTest remainingPairs stepAt)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

variable {d s t u : MachineState} {l : Layer} {p : Place} {h : Hash} {a : Plan}
  {x y m i j : Nat} {xs ys : List Nat}

def Tape (d : MachineState) (base pos last : Nat) (xs : List Nat) : Prop :=
  last = pos + 4*xs.length ∧ TopBatch.Output d pos (xs.map fun k => base+32*k)

def takes (a : Plan) (l : Layer) (d : MachineState) (x y : Nat) :=
  Uniform2752.JoinOffers.fresh (stepAt d 1) (x,y) && rootTest a l (x,y)

def charges (a : Plan) (l : Layer) (d : MachineState) (xs ys : List Nat) :=
  (xs.flatMap fun x => ys.filter (takes a l d x)).length

theorem charges_cons :
    charges a l d (x::xs) ys =
      (ys.filter (takes a l d x)).length + charges a l d xs ys := by
  simp only [charges,List.flatMap_cons,List.length_append]

theorem charges_eq :
    charges a l d (vector (a.child 2)) (vector (a.child 3)) =
      (remainingPairs a l (stepAt d 1)).length := by
  have aux (L R : List Nat) :
      charges a l d L R =
        ((Uniform2752.JoinReuse.rows (rootTest a l) L R).filter
          (Uniform2752.JoinOffers.fresh (stepAt d 1))).length := by
    induction L with
    | nil => rfl
    | cons x xs ih =>
      rw [charges_cons,ih]
      simp only [Uniform2752.JoinReuse.rows,List.flatMap_cons,List.filter_append,
        List.length_append,List.filter_map,List.length_map]
      rw [List.filter_filter]
      rfl
  exact aux _ _

open JoinRecover (Child)
open Uniform2752.JoinPackets (Body)
open Uniform2752.JoinStore (cells refs load)
local instance bodyEq : DecidableEq Body := Classical.typeDecidableEq _

private theorem lt_cells {X : Type} [DecidableEq X] (A B : List X)
    (mem : x ∈ refs A B) : x < (cells A B).length := by
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp mem
  exact List.idxOf_lt_length_iff.mpr
    (Uniform2752.JoinStore.mem_cells.mpr (List.mem_append_right _ hb))

theorem read_label {c : Child} (v : JoinSweep.Saved l j d m c)
    (mem : x ∈ vector c) :
    read d (c.start+32*x+24) = (normalized c x).val % 2^120 % m := by
  have lt := lt_cells c.first c.batch mem
  rw [v.result.produced.output.labels _ lt]
  simp only [normalized,load,JoinAction.slots,List.getElem?_eq_getElem lt,Option.map_some,
    Option.getD_some]

#print axioms charges_eq
#print axioms read_label

end
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch.Recovery
