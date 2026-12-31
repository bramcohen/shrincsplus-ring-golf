import Alias29SrValues
import Alias29SrStable
import Alias29ColumnSelect

namespace Alias29.Images.Tree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Scheme
open FieldTree FieldTree.Sr
open Alias29.Shortage (leafCirc leafRepeat leafCoeffs qLow qLow_one)
open Alias29.Shortage.Final (book clean)
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 350000
attribute [local irreducible] book
namespace Trace

variable {h : Hash} {α β : Type}

def Safe (h : Hash) (p : OracleComp HashSpec α) : Prop := ∀ q ∈ asked h p, q ∉ book

theorem toClean {p : OracleComp HashSpec α} (s : Safe h p) : clean h p := by
  induction p using OracleComp.inductionOn with
  | pure a => trivial
  | query_bind q k ih =>
    change ∀ x ∈ q :: asked h (k (h q)), x ∉ book at s
    exact ⟨s q (by simp),ih _ (fun x hx => s x (List.mem_cons_of_mem _ hx))⟩

theorem pureEq (x : α) : Safe h (pure x) := by simp [Safe]
theorem bindEq {p : OracleComp HashSpec α} {f : α → OracleComp HashSpec β}
    (x : Safe h p) (y : ∀ a, Safe h (f a)) : Safe h (p >>= f) := by
  intro q hq
  rw [asked_bind,List.mem_append] at hq
  exact hq.elim (x _) (y _ _)
theorem mapEq {p : OracleComp HashSpec α} {f : α → β} (x : Safe h p) : Safe h (f <$> p) := by
  rw [map_eq_bind_pure_comp]
  exact bindEq x fun _ => pureEq _
theorem seqEq {p : Nat → OracleComp HashSpec α} {n i : Nat} (x : ∀ j, Safe h (p j)) :
    Safe h (seqM p n i) := by
  induction n generalizing i with
  | zero => exact pureEq []
  | succ n ih =>
    rw [seqM]
    exact bindEq (x _) fun _ => bindEq ih fun _ => pureEq _
theorem qEq {q : Query} (x : Alias29.Shortage.LeafCall q) : Safe h (hQuery q) := by
  simp [Safe,x.outside.2]

theorem co (sk : SecretKey) (i : Nat) : Safe h (coefsM (seed128 sk) 3 0 i) := by
  unfold coefsM
  apply bindEq
  · exact seqEq fun j => qEq (leafCoeffs _ _ _)
  · exact fun _ => pureEq _
theorem chain (i j k n : Nat) (x : Node) : Safe h (htChainM 3 0 i j k n x) := by
  induction n generalizing k x with
  | zero => exact pureEq _
  | succ n ih =>
    rw [htChainM]
    exact bindEq (qEq (leafCirc _ _ _ _ _ (.inl rfl))) fun _ => ih _ _

theorem fold (i j : Nat) (xs : List Node) (k n : Nat) (x : Node) : Safe h (foldChainM 3 0 i j xs k n x) := by
  induction n generalizing k x with
  | zero => exact pureEq _
  | succ n ih =>
    rw [foldChainM]
    exact bindEq (qEq (leafCirc _ _ _ _ _ (.inl rfl))) fun _ => ih _ _

theorem leaf (i : Nat) (cs ds : List Nat) : Safe h (htLeafM 3 0 i cs ds) := by
  unfold htLeafM
  refine bindEq (seqEq fun c => bindEq (chain _ _ _ _ _) fun _ => bindEq (chain _ _ _ _ _) fun _ => pureEq _) fun _ => ?_
  refine bindEq (seqEq fun c => bindEq (fold _ _ _ _ _ _) fun _ => bindEq (fold _ _ _ _ _ _) fun _ => pureEq _) fun _ => ?_
  refine bindEq (qEq (leafCirc _ _ _ _ _ (.inr rfl))) fun a => ?_
  refine bindEq ?_ fun _ => pureEq _
  unfold leafFinM
  cases DBL 3
  · exact pureEq _
  · exact bindEq (qEq (leafRepeat _ _)) fun _ => pureEq _

theorem loop (sk : SecretKey) (k i : Nat) (cs : List Nat) (xs : List Value) :
    Safe h ((topOps sk fullNode).loop k i cs xs) := by
  induction k generalizing i cs xs with
  | zero => exact pureEq _
  | succ k ih =>
    rw [Routines.loop]
    refine bindEq ?_ fun a => bindEq (mapEq (leaf _ _ _)) fun _ => ih _ _ _
    unfold Routines.prepare
    split
    · exact co _ _
    · exact pureEq _

theorem excluded (q : Query) (hq : qLow q = 0x3200) : q ∉ book := by
  intro hx
  obtain ⟨a,rfl⟩ := (Alias29.Shortage.Final.mem_book _).mp hx
  rw [Pk.repeatQ,qLow_one] at hq
  change (Pk.header 1).toNat % 65536 = 0x3200 at hq
  exact (by decide +kernel : (Pk.header 1).toNat % 65536 ≠ 0x3200) hq

theorem path (c : Ctx) (e : ∀ j i n a b, qLow (c.ask j i n a b) = 0x3200)
    (t : Tr) (k : Nat) : Safe h (searchP c t k) := by
  intro q hq
  rw [SearchP.searchP_mem] at hq
  cases t with
  | tip _ => simp [searchM] at hq
  | join b n l r =>
    obtain ⟨x,y,perm,hx,hy,_⟩ := Signer.search2_log h c b n l r k
    have hit := perm.mem_iff.mp hq
    rcases List.mem_append.mp hit with hx'|hy'
    · obtain ⟨j,i,p,a,d,_,rfl⟩ := Signer.Fit.at h c hx q hx'
      exact excluded _ (e _ _ _ _ _)
    · obtain ⟨j,i,p,a,d,_,rfl⟩ := Signer.Fit.at h c hy q hy'
      exact excluded _ (e _ _ _ _ _)

theorem rootSafe (sk : SecretKey) : Safe h (root sk) := by
  unfold root Routines.compute
  apply bindEq (loop _ _ _ _ _)
  intro xs
  refine mapEq (path _ ?_ _ _)
  intro j i n a b
  simp only [htCtx,wireHN,wireCircuit,qLow_one,if_true,packHdr0,KIND_H_HT,TAG_CIRCUIT,
    BitVec.toNat_ofNat]
  omega
end Trace

theorem clearTree (sk : SecretKey) (step : Picked → BitVec 256 → Loop.Body) (D : Finset Query) :
    Alias29.Shortage.Final.Clear D (plan sk step) :=
  fun _ => Trace.toClean (Trace.rootSafe sk)
#print axioms clearTree
end
end Alias29.Images.Tree
