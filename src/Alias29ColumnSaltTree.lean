import Alias29SrValues
import Alias29SrStable
namespace Alias29.Shortage
open ShrincsGolf ShrincsGolfCandidate.S2795.Wire
open Alias29.Images Alias29.Images.FieldTree Alias29.Images.FieldTree.Sr
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 750000

namespace NoSalt
def LeafCall (q : Query) := qLow q ≠ 2
theorem leafHeader (k i j n b : Nat) (hk : k=0 ∨ k=1 ∨ k=9) :
    let v := (packHdr0 TAG_CIRCUIT k 3 i j n b).toNat % 65536
    v ≠ 2 := by
  simp only [packHdr0,TAG_CIRCUIT,BitVec.toNat_ofNat]
  omega

theorem leafCirc (k i j n : Nat) (xs : List FieldTree.Node) (hk : k=0 ∨ k=1) :
    LeafCall (wireCircuit 1 (by decide) k 3 0 i j n xs) := by
  unfold LeafCall wireCircuit
  rw [qLow_one]
  exact leafHeader k i j n (hiMaskOf xs) (by omega)

theorem leafRepeat (i : Nat) (a : BitVec 256) : LeafCall (wireLeaf2 3 0 i a) := by
  unfold LeafCall wireLeaf2 wireRep
  rw [qLow_one]
  exact leafHeader 9 i 0 0 0 (by decide)

theorem leafCoeffs (i j : Nat) (sk : BitVec 128) : LeafCall (wirePrfHt 3 0 i j sk) := by
  unfold LeafCall wirePrfHt wirePrf
  rw [qLow_one]
  simp only [packHdr0,TAG_PRF,BitVec.toNat_ofNat,ite_true,ite_false,Bool.false_eq_true]
  omega

end NoSalt
end
end Alias29.Shortage
namespace Alias29.Images.Tree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Scheme
open FieldTree
open Alias29.Shortage (qLow)
open Alias29.Shortage.NoSalt (leafCirc leafRepeat leafCoeffs)
noncomputable section
set_option maxRecDepth 4200
set_option maxHeartbeats 190000
namespace SaltSafe
open FixedLeaf (Same pureEq bindEq seqEq)
variable {h g : Hash}
def Agree (h g : Hash) : Prop := ∀ q : Query, qLow q ≠ 2 → h q = g q
theorem qEq (e : Agree h g) {q : Query} (x : Alias29.Shortage.NoSalt.LeafCall q) :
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
end SaltSafe

theorem topLeavesSalt (sk : SecretKey) {h g : Hash} (e : ∀ q : Query, qLow q ≠ 2 → h q = g q) :
    topLeaves sk h = topLeaves sk g := SaltSafe.all e sk
#print axioms topLeavesSalt
end
end Alias29.Images.Tree
