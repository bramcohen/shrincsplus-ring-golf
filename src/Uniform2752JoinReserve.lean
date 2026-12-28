import Uniform2752JoinLowerPiece

/-! Remaining physical HASH allowance before recovery. A lazy append
consumes one internal slot or one weighted tip nonce. Filtering duplicate
values does not restore any of this allowance. -/

namespace Alias29.U2752.JoinSweep.Physical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (base addr lists count count_le list_span capacity modulus Fields)
open TopBatch (w read small)
open Uniform2752.JoinHeap Uniform2752.JoinProducer
open Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip (layer)
open Uniform2752.JoinRows (layout)
open Uniform2752.JoinClean (NoTwins scan)
open Uniform2752.Trees (Shape)
open JoinNode (Node Match)
open JoinRecover (Child)
open Signer.Scan.Attached.Route.LowerCall
open TopBatch.Next (Layout)
open Uniform2752.JoinReplay (Rules Runs)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 19000

variable {l : Layer} {s t : MachineState} {j i n : Nat} {q : Hash}

def residual (l : Layer) (s : MachineState) (i : Nat) :=
  if count l/2 ≤ i then (capacity l i - delivered s l i) * Tip.blocks l
  else 2 * capacity l i - delivered s l i

def reserve (l : Layer) (s : MachineState) := cost (residual l s) (count l-2)

theorem reserve_le (l : Layer) (s : MachineState) : reserve l s ≤ producerLimit l := by
  rw [reserve,← allowance_total]
  generalize count l-2 = n
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [cost,cost]
    refine Nat.add_le_add ?_ ih
    unfold residual allowance
    split
    · exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    · omega

theorem reserve_eq (same : ∀ j, 2 ≤ j → j < count l → delivered t l j = delivered s l j) :
    reserve l t = reserve l s := by
  have low : 2 ≤ count l := by cases l <;> decide
  exact cost_same _ fun j lo hi => by unfold residual; rw [same j lo (by omega)]

theorem reserve_retry (back : Again q l s t) (pos : s.getMem 0xb2008 = s.getMem 0x2008) :
    reserve l t = reserve l s := by
  obtain ⟨restore,_⟩ := back.restored pos
  exact reserve_eq fun _ _ hi => restore.length hi

theorem reserve_append (lo : 2 ≤ i) (hi : i < count l)
    (room : delivered s l i < capacity l i)
    (added : delivered t l i = delivered s l i + 1)
    (same : ∀ j, 2 ≤ j → j < count l → i ≠ j → delivered t l j = delivered s l j) :
    (if count l/2 ≤ i then Tip.blocks l else 1) + reserve l t = reserve l s := by
  have charge : (if count l/2 ≤ i then Tip.blocks l else 1) + residual l t i =
      residual l s i := by
    unfold residual
    rw [added]
    split
    · have e : capacity l i - delivered s l i = 1 + (capacity l i - (delivered s l i + 1)) := by omega
      rw [e,Nat.add_mul,Nat.one_mul]
    · omega
  have other (j : Nat) (low : 2 ≤ j) (high : j < count l) (ne : i ≠ j) :
      residual l t j = residual l s j := by unfold residual;rw [same j low high ne]
  suffices claim : ∀ n, i < n+2 → n+2 ≤ count l →
      (if count l/2 ≤ i then Tip.blocks l else 1) + cost (residual l t) n =
        cost (residual l s) n from claim _ (by omega) (by omega)
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
    intro a b
    rw [cost,cost]
    by_cases last : i = n+2
    · have rest : cost (residual l t) n = cost (residual l s) n :=
        cost_same n fun j lj hj => other j lj (by omega) (by omega)
      subst i
      omega
    · have step := other (n+2) (by omega) (by omega) last
      have rest := ih (by omega) (by omega)
      omega

theorem recovery_room (inner : j < count l/2) (size : delivered s l j ≤ capacity l j) :
    capacity l j ≤ residual l s j := by
  rw [residual,if_neg (by omega)]
  omega

#print axioms reserve_le
#print axioms reserve_retry
#print axioms reserve_append
end
end Alias29.U2752.JoinSweep.Physical
