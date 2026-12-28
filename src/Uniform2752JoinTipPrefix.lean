import Uniform2752JoinTipStep

/-! Identify the machine's nonces with the leaf of the replay tree.
The completed first and batch lists agree at a leaf. Its uniqueness
therefore suffices at every intermediate length. -/

namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinProducer Uniform2752.JoinHeap
open Uniform2752.JoinPackets (Body)
open Uniform2752.JoinClean (scan Unique)
open LowerFrames (tipPC)
open HT3.Matched (Table)
open JoinExtend (Records)
open RingRows (Run)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000

def entries (T : Tree) (f : Tree.Prepare) (q : Hash) (j n : Nat) :=
  (List.range n).map (T.tip f (table q) j)

variable {T : Tree} {f : Tree.Prepare} {q : Hash} {j n cap : Nat} {l : Layer} {s : MachineState}

theorem lists (T : Tree) (f : Tree.Prepare) (q : Hash) (j n : Nat) :
    (scan T f).run (table q) j (.leaf n) =
      ⟨entries T f q j n,entries T f q j n⟩ := by
  rw [Uniform2752.JoinReplay.Rules.run]
  rfl

theorem next (T : Tree) (f : Tree.Prepare) (q : Hash) (j n : Nat) :
    entries T f q j (n+1) = entries T f q j n ++ [T.tip f (table q) j n] := by
  rw [entries,entries,List.range_succ,List.map_append]
  rfl

theorem clean (unique : Unique T f (table q) j (.leaf cap)) (le : n ≤ cap) :
    ((entries T f q j n).map ((scan T f).read (table q) j)).Nodup := by
  unfold Uniform2752.JoinClean.Unique at unique
  rw [lists] at unique
  exact List.Nodup.sublist (((List.range_sublist.mpr le).map _).map _) unique.1

theorem append_tip (hl : T.layer = layer l) (shape : fits T.layer j (.leaf cap) = true)
    (unique : Unique T f (table q) j (.leaf cap)) (room : n < cap)
    (pc : s.pc = tipPC l) (ready : TopHash.TipReady s)
    (h : Table s n 1) (input : Input s (T.producer j) (firstBody f q j n))
    (prior : JoinExtend.Records s ((scan T f).read (table q) j) (entries T f q j n)) :
    ∃ t, Run q s t (blocks l) ∧ Returned l s t n ∧
      JoinExtend.Records t ((scan T f).read (table q) j) (entries T f q j (n+1)) := by
  rw [fits,decide_eq_true_eq] at shape
  have size : (entries T f q j n).length = n := by rw [entries,List.length_map,List.length_range]
  have ok := clean unique (Nat.succ_le_of_lt room)
  rw [next] at ok ⊢
  have eq := step (s := s) (A := entries T f q j n) q f hl shape.1 shape.2.1 pc ready
  rw [size] at eq
  exact eq h (by omega) input prior ok

#print axioms append_tip
end
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip
