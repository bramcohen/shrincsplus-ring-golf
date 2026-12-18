import Alias29SrStable
import Alias29ColumnFamilySource
namespace Alias29.Shortage.Keys.Family.Ht
open ShrincsGolf ShrincsGolfCandidate.S2795.Wire
open Alias29.Images Alias29.Images.FieldTree Alias29.Images.FieldTree.Sr
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 750000

open OracleComp OracleSpec Tree.FixedLeaf
open ShrincsGolfCandidate.S2795.Scheme
def available (q : Query) := qLow q%4096 ∈ ([0,256,2304,1] : List Nat)
theorem shared {D : Finset Query} {x y : D → Ans} {l : Nat} (h : l ≤ 3) (a : Agrees l x y)
    (q : Query) (e : available q) : Final.table x q = Final.table y q := by
  simp only [available,List.mem_cons,List.not_mem_nil,or_false] at e
  unfold Final.table Alias29.Contest.extend
  by_cases u : q ∈ D
  · have ex := a ⟨q,u⟩ (by
      rintro ⟨_,t⟩
      simp only at t
      rcases t with z|z
      · split at z <;> omega
      · omega) (by simp only;omega)
    rw [dif_pos u,dif_pos u,ex]
  · rw [dif_neg u,dif_neg u]
variable (L T : Nat)
theorem leafHeader (k i j n b : Nat) (hk : k=0 ∨ k=1 ∨ k=9) :
    let v := (packHdr0 TAG_CIRCUIT k L i j n b).toNat % 65536
    v%4096 ∈ ([0,256,2304,1] : List Nat) := by
  simp only [packHdr0,TAG_CIRCUIT,BitVec.toNat_ofNat]
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

theorem leafCirc (k i j n : Nat) (xs : List FieldTree.Node) (hk : k=0 ∨ k=1) :
    available (wireCircuit 1 (by decide) k L T i j n xs) := by
  unfold available wireCircuit
  rw [qLow_one]
  exact leafHeader L k i j n (hiMaskOf xs) (by omega)

theorem leafRepeat (i : Nat) (a : BitVec 256) : available (wireLeaf2 L T i a) := by
  unfold available wireLeaf2 wireRep
  rw [qLow_one]
  exact leafHeader L 9 i 0 0 0 (by decide)

theorem leafCoeffs (i j : Nat) (sk : BitVec 128) : available (wirePrfHt L T i j sk) := by
  unfold available wirePrfHt wirePrf
  rw [qLow_one]
  simp only [packHdr0,TAG_PRF,BitVec.toNat_ofNat,ite_true,ite_false,Bool.false_eq_true]
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega


def coeff (sk : BitVec 128) (h : Hash) (i : Nat) :=
  evalWithAnswerFn h (coefsM sk L T (i/12))
def nd (sk : BitVec 128) (h : Hash) (i : Nat) :=
  (evalWithAnswerFn h (htLeafM L T i (coeff L T sk h i) [])).1
variable {h g : Hash}
def Agree (h g : Hash) : Prop := ∀ q : Query, available q → h q = g q
theorem qEq (e : Agree h g) {q : Query} (x : available q) : Same h g (hQuery q) := e q x
variable (e : Agree h g)
include e
theorem co (sk : BitVec 128) (i : Nat) : coeff L T sk h i = coeff L T sk g i := by
  unfold coeff coefsM
  apply bindEq
  · exact seqEq fun j => qEq e (leafCoeffs L T _ _ _)
  · exact fun _ => pureEq _

theorem chain (i j k n : Nat) (x : Node) : Same h g (htChainM L T i j k n x) := by
  induction n generalizing k x with
  | zero => exact pureEq _
  | succ n ih =>
    rw [htChainM]
    exact bindEq (qEq e (leafCirc L T _ _ _ _ _ (.inl rfl))) fun _ => ih _ _

theorem fold (i j : Nat) (xs : List Node) (k n : Nat) (x : Node) : Same h g (foldChainM L T i j xs k n x) := by
  induction n generalizing k x with
  | zero => exact pureEq _
  | succ n ih =>
    rw [foldChainM]
    exact bindEq (qEq e (leafCirc L T _ _ _ _ _ (.inl rfl))) fun _ => ih _ _

theorem leaf (i : Nat) (cs ds : List Nat) : Same h g (htLeafM L T i cs ds) := by
  unfold htLeafM
  refine bindEq (seqEq fun c => bindEq (chain L T e _ _ _ _ _) fun _ => bindEq (chain L T e _ _ _ _ _) fun _ => pureEq _) fun _ => ?_
  refine bindEq (seqEq fun c => bindEq (fold L T e _ _ _ _ _ _) fun _ => bindEq (fold L T e _ _ _ _ _ _) fun _ => pureEq _) fun _ => ?_
  refine bindEq (qEq e (leafCirc L T _ _ _ _ _ (.inr rfl))) fun a => ?_
  refine bindEq ?_ fun _ => pureEq _
  unfold leafFinM
  cases DBL L
  · exact pureEq _
  · exact bindEq (qEq e (leafRepeat L T _ _)) fun _ => pureEq _


theorem stable (sk : BitVec 128) (i : Nat) : nd L T sk h i = nd L T sk g i := by
  unfold nd
  rw [co L T e]
  exact congrArg Prod.fst (leaf L T e i _ _)
#print axioms stable
end
end Alias29.Shortage.Keys.Family.Ht
