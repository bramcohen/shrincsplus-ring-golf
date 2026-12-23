import Uniform2754LightScreenKg
import Alias29TreeCoef
import Alias29PkCore

/-! UNTESTED. Which keygen queries are unframed: a structural test, and what is proved against it.

A framed query is `msg r m = mkQuery 1 (words r m)`: one block whose first word is `3`. So a query that has another number of blocks, or a first word different from `3`, is unframed
(`frame_none_of_word0`). The keygen queries are built by wire constructors with their own headers: the pseudo-random function query `wirePrf` has header low byte `1` (`TAG_PRF`), the
pair query `merge` has first word `0x80003200` and `repeatQ j` has `0x80003a00 + 2^33 j`. Here these three are shown unframed, `PathIn` is closed under bind and sequences, and so the
coefficient routine `coefsM` is unframed along every path. The precise missing invariant for `kg_mergeH` is the same statement for the remaining wire constructors of the key generation
(`wireF`, `wireFold`, `wireFoldLeaf`, the final leaf query and the search queries of the top), and the identification of the machine run with the ideal key plan (the queries of an `ExecSim`
are the queries of the ideal program, step by step). Neither is shown here. -/
namespace Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open _root_.Alias29.Images _root_.Alias29.Contest
open ShrincsGolfCandidate.S2795.Wire
open scoped ENNReal Classical
noncomputable section

/-- UNTESTED. A query with a first word other than `3`, or with more than one block, is unframed. -/
theorem frame_none_of_word0 (q : Query) (h : q.1 ≠ 0 ∨ unpackWord q.2 0 ≠ 3) : frame q = none := by
  cases hfr : frame q with
  | none => rfl
  | some p =>
    exfalso
    obtain ⟨r,m⟩ := p
    have e : msg r m = q := frame_eq.mp hfr
    subst e
    rcases h with h | h
    · exact h rfl
    · apply h
      unfold msg
      rw [query_word 1 (by decide) _ (by decide)]
      rfl

/-- UNTESTED. The pair query of the key generation is unframed. -/
theorem merge_unframed (p : BitVec 128 × BitVec 128) : frame (Pk.merge p) = none := by
  refine frame_none_of_word0 _ (Or.inr ?_)
  unfold Pk.merge
  rw [query_word 1 (by decide) _ (by decide)]
  show (2147496448 : BitVec 64) ≠ 3
  decide

/-- UNTESTED. The repeat query of the key generation is unframed. -/
theorem repeatQ_unframed (j : Nat) (a : BitVec 256) : frame (Pk.repeatQ j a) = none := by
  refine frame_none_of_word0 _ (Or.inr ?_)
  unfold Pk.repeatQ
  rw [query_word 1 (by decide) _ (by decide)]
  intro e
  have x := congrArg BitVec.toNat e
  have h3 : (3 : BitVec 64).toNat = 3 := rfl
  simp only [Pk.header,BitVec.toNat_ofNat,Nat.reducePow,Nat.reduceMod,h3] at x
  omega

/-- UNTESTED. The pseudo-random function query of the key generation is unframed. -/
theorem prf_unframed (isBgs : Bool) (layer word1 idx1 idx2 : Nat) (skSeed : BitVec 128) :
    frame (FieldTree.wirePrf isBgs layer word1 idx1 idx2 skSeed) = none := by
  refine frame_none_of_word0 _ (Or.inr ?_)
  unfold FieldTree.wirePrf
  rw [query_word 1 (by decide) _ (by decide)]
  simp only [if_true]
  intro e
  have x := congrArg BitVec.toNat e
  have h3 : (3 : BitVec 64).toNat = 3 := rfl
  simp only [FieldTree.packHdr0,FieldTree.TAG_PRF,BitVec.toNat_ofNat,Nat.reducePow,Nat.reduceMod,h3] at x
  omega

/-- UNTESTED. A program with no query has every path in any set. -/
theorem pathIn_pure {A : Type} (h : Hash) (S : Query → Prop) (a : A) :
    PathIn h S (pure a : OracleComp HashSpec A) := trivial

/-- UNTESTED. Paths of a bind: the head, then the continuation at the head result. -/
theorem pathIn_bind {A B : Type} (h : Hash) (S : Query → Prop) (p : OracleComp HashSpec A)
    (k : A → OracleComp HashSpec B) (hp : PathIn h S p)
    (hk : PathIn h S (k (evalWithAnswerFn h p))) : PathIn h S (p >>= k) := by
  induction p using OracleComp.inductionOn with
  | pure a =>
    rw [pure_bind]
    exact hk
  | query_bind q f ih =>
    rw [bind_assoc]
    obtain ⟨hq,hf⟩ : S q ∧ PathIn h S (f (h q)) := hp
    rw [evalWithAnswerFn_bind] at hk
    exact ⟨hq,ih (h q) hf hk⟩

/-- UNTESTED. A sequence of queries, each unframed, is unframed along every path. -/
theorem pathIn_seqM {A : Type} (h : Hash) (S : Query → Prop) (f : Nat → OracleComp HashSpec A)
    (hf : ∀ j, PathIn h S (f j)) (n i : Nat) : PathIn h S (FieldTree.seqM f n i) := by
  induction n generalizing i with
  | zero => exact pathIn_pure h S _
  | succ n ih =>
    simp only [FieldTree.seqM]
    exact pathIn_bind h S _ _ (hf i) (pathIn_bind h S _ _ (ih (i+1)) (pathIn_pure h S _))

/-- UNTESTED. The coefficient routine of the key generation is unframed along every path. -/
theorem coefsM_unframed (h : Hash) (seed : BitVec 128) (l tree g : Nat) :
    PathIn h (fun q => frame q = none) (FieldTree.coefsM seed l tree g) := by
  unfold FieldTree.coefsM
  refine pathIn_bind h _ _ _ (pathIn_seqM h _ _ (fun c => ?_) _ _) (pathIn_pure h _ _)
  exact ⟨prf_unframed _ _ _ _ _ _,trivial⟩

#print axioms frame_none_of_word0
#print axioms merge_unframed
#print axioms repeatQ_unframed
#print axioms prf_unframed
#print axioms pathIn_bind
#print axioms coefsM_unframed
end
end Short2755.Primary.RootGame.Alias29.External.Projection
