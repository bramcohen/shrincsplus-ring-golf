import Uniform2754LightScreenUnframed
import Alias29TreeLeafRun

/-! UNTESTED. The leaf queries of the key generation are unframed.

The header word of a query built by `packHdr0 tag ...` has low byte `tag % 256` (all other fields start at bit 8), so it is not `3` when the tag is not `3` modulo 256. The circuit queries
(`wireCircuit`, so `wireF`, `wireFold`, `wireFoldLeaf`) have tag `TAG_CIRCUIT = 0` and the repeat query `wireRep` (so `wireLeaf2`) the same tag, hence all are unframed whatever their number of blocks.
Then `htChainM`, `foldChainM`, `leafFinM` and `htLeafM` are unframed along every answer path. The search queries of the top remain. -/
namespace Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open _root_.Alias29.Images _root_.Alias29.Images.FieldTree
open ShrincsGolfCandidate.S2795.Wire
open scoped ENNReal Classical
noncomputable section

/-- UNTESTED. The header word is not `3` when the tag is not `3` modulo 256. -/
theorem packHdr0_ne_three (tag kind layer idx1 idx2 step hiMask : Nat) (h : tag % 256 ≠ 3) :
    packHdr0 tag kind layer idx1 idx2 step hiMask ≠ 3 := by
  intro e
  have x := congrArg BitVec.toNat e
  have h3 : (3 : BitVec 64).toNat = 3 := rfl
  simp only [packHdr0,BitVec.toNat_ofNat,Nat.reducePow,h3] at x
  omega

/-- UNTESTED. A query whose first word is not `3` is unframed, for any number of blocks. -/
theorem frame_none_of_mk (b : Nat) (hb : 1 ≤ b) (w : Nat → BitVec 64) (h : w 0 ≠ 3) :
    frame (mkQuery b hb w) = none :=
  frame_none_of_word0 _ (Or.inr (by rw [query_word b hb _ (by omega)]; exact h))

/-- UNTESTED. Circuit queries are unframed. -/
theorem wireCircuit_unframed (b : Nat) (hb : 1 ≤ b) (kind layer word1 idx1 idx2 step : Nat)
    (nodes : List Node) : frame (wireCircuit b hb kind layer word1 idx1 idx2 step nodes) = none := by
  unfold wireCircuit
  refine frame_none_of_mk _ _ _ ?_
  simp only [if_true]
  exact packHdr0_ne_three _ _ _ _ _ _ _ (by decide)

/-- UNTESTED. Repeat queries are unframed. -/
theorem wireRep_unframed (kind layer word1 idx1 idx2 j : Nat) (x : BitVec 256) :
    frame (wireRep kind layer word1 idx1 idx2 j x) = none := by
  unfold wireRep
  refine frame_none_of_mk _ _ _ ?_
  simp only [if_true]
  exact packHdr0_ne_three _ _ _ _ _ _ _ (by decide)

/-- UNTESTED. The chain of one leaf is unframed along every path. -/
theorem htChainM_unframed (h : Hash) (l tree lf ch : Nat) :
    ∀ steps st nd, PathIn h (fun q => frame q = none) (htChainM l tree lf ch st steps nd) := by
  intro steps
  induction steps with
  | zero => intro st nd; exact pathIn_pure h _ _
  | succ n ih =>
    intro st nd
    simp only [htChainM]
    exact pathIn_bind h _ _ _ ⟨wireCircuit_unframed 1 (by decide) _ _ _ _ _ _ _,trivial⟩ (ih _ _)

/-- UNTESTED. The folded chain is unframed along every path. -/
theorem foldChainM_unframed (h : Hash) (l tree lf c : Nat) (es : List Node) :
    ∀ n st x, PathIn h (fun q => frame q = none) (foldChainM l tree lf c es st n x) := by
  intro n
  induction n with
  | zero => intro st x; exact pathIn_pure h _ _
  | succ n ih =>
    intro st x
    simp only [foldChainM]
    exact pathIn_bind h _ _ _ ⟨wireCircuit_unframed 1 (by decide) _ _ _ _ _ _ _,trivial⟩ (ih _ _)

/-- UNTESTED. The final leaf step is unframed along every path. -/
theorem leafFinM_unframed (h : Hash) (l tree lf : Nat) (ans : BitVec 256) :
    PathIn h (fun q => frame q = none) (leafFinM l tree lf ans) := by
  unfold leafFinM
  cases DBL l
  · exact pathIn_pure h _ _
  · exact pathIn_bind h _ _ _ ⟨wireRep_unframed _ _ _ _ _ _ _,trivial⟩ (pathIn_pure h _ _)

/-- UNTESTED. The leaf routine of the key generation is unframed along every path. -/
theorem htLeafM_unframed (h : Hash) (l tree lf : Nat) (coefs ds : List Nat) :
    PathIn h (fun q => frame q = none) (htLeafM l tree lf coefs ds) := by
  unfold htLeafM
  refine pathIn_bind h _ _ _ (pathIn_seqM h _ _ (fun c => by
    refine pathIn_bind h _ _ _ (htChainM_unframed h _ _ _ _ _ _ _) ?_
    refine pathIn_bind h _ _ _ (htChainM_unframed h _ _ _ _ _ _ _) ?_
    exact pathIn_pure h _ _) _ _) ?_
  refine pathIn_bind h _ _ _ (pathIn_seqM h _ _ (fun c => by
    refine pathIn_bind h _ _ _ (foldChainM_unframed h _ _ _ _ _ _ _ _) ?_
    refine pathIn_bind h _ _ _ (foldChainM_unframed h _ _ _ _ _ _ _ _) ?_
    exact pathIn_pure h _ _) _ _) ?_
  refine pathIn_bind h _ _ _ ⟨wireCircuit_unframed 1 (by decide) _ _ _ _ _ _ _,trivial⟩ ?_
  refine pathIn_bind h _ _ _ (leafFinM_unframed h _ _ _ _) ?_
  exact pathIn_pure h _ _

#print axioms packHdr0_ne_three
#print axioms htChainM_unframed
#print axioms htLeafM_unframed
end
end Short2755.Primary.RootGame.Alias29.External.Projection
