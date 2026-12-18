import Alias29SrClean
import Alias29SrVerified

namespace Alias29.Images.Tree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Scheme
open FieldTree FieldTree.Sr
noncomputable section
set_option maxRecDepth 6500
set_option maxHeartbeats 250000

theorem stableTree (D : Finset Query) (sk : SecretKey) :
    Alias29.Shortage.Final.Stable (publicTree sk) D :=
  by
    let f : Picked → BitVec 256 → Loop.Body := fun _ _ _ _ => pure .stop
    have eq : projected (plan sk f) = publicTree sk := rfl
    rw [← eq]
    exact Alias29.Shortage.Final.stable_pair (clearTree sk f D)

theorem evalRoot (sk : SecretKey) (h : Hash) :
    evalWithAnswerFn h (root sk) =
      Option.map (Picked.mk ((topLeaves sk h).map fromNode))
       (evalWithAnswerFn h (searchM (htCtx 3 0 (topLeaves sk h)) (htShape 3) 9)) := by
  rw [root,Routines.compute,evalWithAnswerFn_bind,evalLoop,
    searchTop,evalWithAnswerFn_map,List.map_map,show toNode ∘ fromNode = id from funext to_from,
    List.map_id,SearchP.searchP_eq]

theorem goodWord {h : Hash} {c : Ctx} {t : Tr} {k i : Nat} {x : VT} (hx : x.Good h c t k i) :
    (topWord x).toNat = x.val.toNat ∧ (topWord x).toNat < Alt131.radix := by
  have e : InMerkle x.val := by
    cases t <;> cases x <;> simp only [VT.Good,VT.val] at *
    · rw [hx.2]; exact inMerkle_merkleNodeOf _
    · rw [hx.2.1]; exact inMerkle_merkleNodeOf _
  have lt : x.val.toNat < 2^128 := e.trans (by decide : MERKLE_RADIX < 2^128)
  rw [topWord,BitVec.extractLsb'_toNat,Nat.shiftRight_zero,Nat.mod_eq_of_lt lt]
  exact ⟨rfl,e⟩

theorem goodPair {t : Tr} {c : Ctx} {h : Hash} {p : VT × VT}
    (b : (match t with | .tip _ => 0 | .join z _ _ _ => z) = 19) (e : PairGood h c t 9 p) :
    (topWord p.1).toNat < Alt131.radix ∧ (topWord p.2).toNat < Alt131.radix ∧
      (topWord p.1).toNat%524288 = (topWord p.2).toNat%524288 := by
  cases t with
  | tip _ => contradiction
  | join z _ _ _ =>
    change z = 19 at b
    subst z
    rw [PairGood] at e
    obtain ⟨a,l,r⟩ := e
    obtain ⟨eq1,h1⟩ := goodWord l
    obtain ⟨eq2,h2⟩ := goodWord r
    refine ⟨h1,h2,?_⟩
    rw [eq1,eq2]
    exact beq_iff_eq.mp a

theorem chosenFacts {sk : SecretKey} {h : Hash} {v : Picked}
    (found : evalWithAnswerFn h (root sk) = some v) :
    (topWord v.pair.1).toNat < Alt131.radix ∧ (topWord v.pair.2).toNat < Alt131.radix ∧
      (topWord v.pair.1).toNat%524288 = (topWord v.pair.2).toNat%524288 := by
  rw [evalRoot] at found
  obtain ⟨p,ok,rfl⟩ := Option.map_eq_some_iff.1 found
  exact goodPair (t:=htShape 3) (by decide +kernel) (Signer.search2M_good _ _ _ _ p ok)

#print axioms stableTree
#print axioms chosenFacts
end
end Alias29.Images.Tree
