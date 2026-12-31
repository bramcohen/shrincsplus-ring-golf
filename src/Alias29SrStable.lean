import Alias29SrLeafValues
import Alias29SrWire

namespace Alias29.Images.Tree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Scheme
open FieldTree
open Alias29.Shortage (siteBook leafCirc leafRepeat leafCoeffs)
noncomputable section
set_option maxRecDepth 4200
set_option maxHeartbeats 190000
namespace FixedLeaf

variable {h g : Hash} {α β : Type}
def Same (h g : Hash) (p : OracleComp HashSpec α) : Prop := evalWithAnswerFn h p = evalWithAnswerFn g p
def Agree (h g : Hash) : Prop := ∀ q : Query, Alias29.Shortage.LeafCall q → h q = g q

theorem pureEq (x : α) : Same h g (pure x) := rfl
theorem bindEq {p : OracleComp HashSpec α} {f : α → OracleComp HashSpec β}
    (x : Same h g p) (y : ∀ a, Same h g (f a)) : Same h g (p >>= f) := by
  unfold Same at *
  rw [evalWithAnswerFn_bind,evalWithAnswerFn_bind,x,y]
theorem seqEq {p : Nat → OracleComp HashSpec α} {n i : Nat} (x : ∀ j, Same h g (p j)) :
    Same h g (seqM p n i) := by
  induction n generalizing i with
  | zero => exact pureEq []
  | succ n ih =>
    rw [seqM]
    exact bindEq (x _) fun _ => bindEq ih fun _ => pureEq _
theorem qEq (e : Agree h g) {q : Query} (x : Alias29.Shortage.LeafCall q) :
    Same h g (hQuery q) := e q x

variable (e : Agree h g)
include e
theorem co (sk : SecretKey) (i : Nat) : coefficients sk h i = coefficients sk g i := by
  unfold coefficients coefsM
  apply bindEq
  · exact seqEq fun j => qEq e (leafCoeffs _ _ _)
  · exact fun _ => pureEq _

theorem chain (i j k n : Nat) (x : Node) : Same h g (htChainM 3 0 i j k n x) := by
  induction n generalizing k x with
  | zero => exact pureEq _
  | succ n ih =>
    rw [htChainM]
    exact bindEq (qEq e (leafCirc _ _ _ _ _ (.inl rfl))) fun _ => ih _ _

theorem fold (i j : Nat) (xs : List Node) (k n : Nat) (x : Node) : Same h g (foldChainM 3 0 i j xs k n x) := by
  induction n generalizing k x with
  | zero => exact pureEq _
  | succ n ih =>
    rw [foldChainM]
    exact bindEq (qEq e (leafCirc _ _ _ _ _ (.inl rfl))) fun _ => ih _ _

theorem leaf (i : Nat) (cs ds : List Nat) : Same h g (htLeafM 3 0 i cs ds) := by
  unfold htLeafM
  refine bindEq (seqEq fun c => bindEq (chain e _ _ _ _ _) fun _ => bindEq (chain e _ _ _ _ _) fun _ => pureEq _) fun _ => ?_
  refine bindEq (seqEq fun c => bindEq (fold e _ _ _ _ _ _) fun _ => bindEq (fold e _ _ _ _ _ _) fun _ => pureEq _) fun _ => ?_
  refine bindEq (qEq e (leafCirc _ _ _ _ _ (.inr rfl))) fun a => ?_
  refine bindEq ?_ fun _ => pureEq _
  unfold leafFinM
  cases DBL 3
  · exact pureEq _
  · exact bindEq (qEq e (leafRepeat _ _)) fun _ => pureEq _

theorem all (sk : SecretKey) : topLeaves sk h = topLeaves sk g := by
  apply List.map_congr_left
  intro i _
  unfold topLeaf
  rw [co e]
  exact congrArg Prod.fst (leaf e i _ _)
end FixedLeaf

theorem topLeavesSite (sk : SecretKey) {h g : Hash} (e : ∀ q : Query, q ∉ siteBook → h q = g q) :
    topLeaves sk h = topLeaves sk g :=
  FixedLeaf.all (fun q a => e q a.outside.1) sk

theorem topLeavesFinal (sk : SecretKey) {h g : Hash} (e : ∀ q : Query, q ∉ Alias29.Shortage.Final.book → h q = g q) :
    topLeaves sk h = topLeaves sk g :=
  FixedLeaf.all (fun q a => e q a.outside.2) sk
#print axioms FixedLeaf.all
#print axioms topLeavesSite
#print axioms topLeavesFinal
end
end Alias29.Images.Tree
