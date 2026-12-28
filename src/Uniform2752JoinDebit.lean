import Uniform2752JoinPreserve

/-! Each lower lazy HASH reduces the cost of the eventual batch by
exactly one. A cursor-only step leaves the cost unchanged. -/

namespace Alias29.U2752.JoinSweep
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinProducer Uniform2752.JoinHeap
open Uniform2752.JoinClean (scan pack)
open Uniform2752.JoinReuse (Pair)
open Uniform2752.JoinPackets (header)
open Uniform2752.Trees (Shape)
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall
open JoinNode (Node Match)
open JoinAction (slots)
open TopBatch.Next (Layout)
open TopBatch (w read)
open LowerFrames (count_le count base capacity modulus)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 21000

def Plan.debit (plan : Plan) (i blocks : Nat) : Plan :=
  {plan with charge := fun j => if j = i then plan.charge j - blocks else plan.charge j}

def AllSaved (plan : Plan) (a : Layer) (q : Hash) (s : MachineState)
    (T : Tree) (f : Tree.Prepare) :=
  ∀ j, 2 ≤ j → j < count a → Suspended plan a q s T f j

variable {plan : Plan} {a : Layer} {q : Hash} {s t : MachineState}
  {T : Tree} {f : Tree.Prepare} {i j blocks : Nat}

theorem cost_same {p r : Nat → Nat} (n : Nat)
    (eq : ∀ i, 2 ≤ i → i < n+2 → p i = r i) : cost p n = cost r n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cost,cost,eq (n+2) (by omega) (by omega),ih (fun i lo hi => eq i lo (by omega))]

theorem Plan.cost_debit (n : Nat) (lo : 2 ≤ i) (hi : i < n+2)
    (le : blocks ≤ plan.charge i) :
    blocks + cost (plan.debit i blocks).charge n = cost plan.charge n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [cost,cost]
    by_cases last : i = n+2
    · subst i
      have e : cost (plan.debit (n+2) blocks).charge n = cost plan.charge n :=
        cost_same n fun j _ hj => by simp [Plan.debit,show j ≠ n+2 by omega]
      rw [e]
      simp only [Plan.debit,if_true]
      omega
    · have e : (plan.debit i blocks).charge (n+2) = plan.charge (n+2) := by
        simp [Plan.debit,Ne.symm last]
      rw [e]
      have := ih (by omega)
      omega

theorem AllSaved.update (h : AllSaved plan a q s T f)
    (lo : 2 ≤ i) (hi : i < count a) (patch : Patch a i s t)
    (le : blocks ≤ plan.charge i)
    (localState : Suspended (plan.debit i blocks) a q t T f i) :
    AllSaved (plan.debit i blocks) a q t T f ∧
    blocks + cost (plan.debit i blocks).charge (count a-2) = cost plan.charge (count a-2) ∧
    ∀ j, 2 ≤ j → j < count a → i ≠ j → delivered t a j = delivered s a j := by
  have keep (j : Nat) (lower : 2 ≤ j) (upper : j < count a) (ne : i ≠ j) :=
    (h j lower upper).preserve patch hi upper ne (plan.debit i blocks).charge
      (by simp [Plan.debit,Ne.symm ne])
  refine ⟨?_,Plan.cost_debit _ lo (by omega) le,fun j l u ne => (keep j l u ne).2⟩
  intro j lower upper
  by_cases eq : i = j
  · subst j;exact localState
  · exact (keep j lower upper eq).1

#print axioms Plan.cost_debit
#print axioms AllSaved.update
end
end Alias29.U2752.JoinSweep
