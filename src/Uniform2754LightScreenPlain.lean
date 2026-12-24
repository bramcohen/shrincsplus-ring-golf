import Uniform2754LightScreenKgActual
import Alias29ColumnSaltClean

/-! UNTESTED. One predicate for the keygen path: unframed and not salt-tagged.

`Plain q` says `frame q = none` and `saltFrame q = none` (low bits of the first word different from two). The old unframed lemmas of the key generation are repeated for this stronger predicate with the
same proofs, since every keygen constructor has header low byte `0` (circuit and repeat), `1` (`wirePrf`), `0x32` or `0x3a` (`merge`, `repeatQ`), none of which is `2`. The old theorems keep their types;
the new ones carry the suffix `_plain`. End result: `kgPlan_publicTree_plain`, the ideal key generation plan makes only plain queries along every answer path, so it is also unchanged by any table that
differs from the base only at salt-tagged addresses. Nothing about the filled table is shown here. -/
namespace Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open _root_.Alias29.Images _root_.Alias29.Images.Tree _root_.Alias29.Images.FieldTree
open _root_.Alias29.Images.FieldTree.Sr _root_.Alias29.Contest
open ShrincsGolfCandidate.S2795.Wire
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 400000

/-- UNTESTED. Unframed and not salt-tagged. -/
def Plain (q : Query) : Prop :=
  frame q = none ∧ _root_.Alias29.Shortage.Replay.Salted.saltFrame q = none

/-- UNTESTED. The header word is not two in its low sixteen bits when the tag is not two modulo 256. -/
theorem packHdr0_lo_ne_two (tag kind layer idx1 idx2 step hiMask : Nat) (h : tag % 256 ≠ 2) :
    (packHdr0 tag kind layer idx1 idx2 step hiMask).toNat % 65536 ≠ 2 := by
  intro e
  simp only [packHdr0,BitVec.toNat_ofNat,Nat.reducePow,Nat.reduceMod] at e
  omega

/-- UNTESTED. A query of any block count whose first word is not three and not two in its low bits is plain. -/
theorem plain_of_mk (b : Nat) (hb : 1 ≤ b) (w : Nat → BitVec 64) (h3 : w 0 ≠ 3)
    (h2 : (w 0).toNat % 65536 ≠ 2) : Plain (mkQuery b hb w) := by
  refine ⟨frame_none_of_mk b hb w h3, ?_⟩
  apply _root_.Alias29.Shortage.Replay.Salted.plain
  unfold _root_.Alias29.Shortage.qLow
  rw [query_word b hb _ (by omega)]
  exact h2

/-- UNTESTED. The pair query of the key generation is plain. -/
theorem merge_plain (p : Startup.Node × Startup.Node) : Plain (Pk.merge p) := by
  refine ⟨merge_unframed p, ?_⟩
  apply _root_.Alias29.Shortage.Replay.Salted.plain
  unfold _root_.Alias29.Shortage.qLow Pk.merge
  rw [query_word 1 (by decide) _ (by decide)]
  show (2147496448 : BitVec 64).toNat % 65536 ≠ 2
  decide

/-- UNTESTED. The repeat query of the key generation is plain. -/
theorem repeatQ_plain (j : Nat) (a : BitVec 256) : Plain (Pk.repeatQ j a) := by
  refine ⟨repeatQ_unframed j a, ?_⟩
  apply _root_.Alias29.Shortage.Replay.Salted.plain
  unfold _root_.Alias29.Shortage.qLow Pk.repeatQ
  rw [query_word 1 (by decide) _ (by decide)]
  intro e
  simp only [Pk.header,BitVec.toNat_ofNat,Nat.reducePow,Nat.reduceMod] at e
  omega

/-- UNTESTED. The pseudo-random function query is plain. -/
theorem prf_plain (isBgs : Bool) (layer word1 idx1 idx2 : Nat) (skSeed : BitVec 128) :
    Plain (FieldTree.wirePrf isBgs layer word1 idx1 idx2 skSeed) := by
  refine ⟨prf_unframed isBgs layer word1 idx1 idx2 skSeed, ?_⟩
  apply _root_.Alias29.Shortage.Replay.Salted.plain
  unfold _root_.Alias29.Shortage.qLow FieldTree.wirePrf
  rw [query_word 1 (by decide) _ (by decide)]
  simp only [↓reduceIte,if_true]
  exact packHdr0_lo_ne_two _ _ _ _ _ _ _ (by decide)

/-- UNTESTED. Circuit queries are plain. -/
theorem wireCircuit_plain (b : Nat) (hb : 1 ≤ b) (kind layer word1 idx1 idx2 step : Nat)
    (nodes : List Node) : Plain (wireCircuit b hb kind layer word1 idx1 idx2 step nodes) := by
  unfold wireCircuit
  refine plain_of_mk _ _ _ ?_ ?_
  · simp only [↓reduceIte,if_true]
    exact packHdr0_ne_three _ _ _ _ _ _ _ (by decide)
  · simp only [↓reduceIte,if_true]
    exact packHdr0_lo_ne_two _ _ _ _ _ _ _ (by decide)

/-- UNTESTED. Repeat queries of the tree are plain. -/
theorem wireRep_plain (kind layer word1 idx1 idx2 j : Nat) (x : BitVec 256) :
    Plain (wireRep kind layer word1 idx1 idx2 j x) := by
  unfold wireRep
  refine plain_of_mk _ _ _ ?_ ?_
  · simp only [↓reduceIte,if_true]
    exact packHdr0_ne_three _ _ _ _ _ _ _ (by decide)
  · simp only [↓reduceIte,if_true]
    exact packHdr0_lo_ne_two _ _ _ _ _ _ _ (by decide)

/-- UNTESTED. The coefficient routine of the key generation is plain along every path. -/
theorem coefsM_plain (h : Hash) (seed : BitVec 128) (l tree g : Nat) :
    PathIn h Plain (FieldTree.coefsM seed l tree g) := by
  unfold FieldTree.coefsM
  refine pathIn_bind h _ _ _ (pathIn_seqM h _ _ (fun c => ?_) _ _) (pathIn_pure h _ _)
  exact ⟨prf_plain _ _ _ _ _ _,trivial⟩

/-- UNTESTED. The chain of one leaf is plain along every path. -/
theorem htChainM_plain (h : Hash) (l tree lf ch : Nat) :
    ∀ steps st nd, PathIn h Plain (htChainM l tree lf ch st steps nd) := by
  intro steps
  induction steps with
  | zero => intro st nd; exact pathIn_pure h _ _
  | succ n ih =>
    intro st nd
    simp only [htChainM]
    exact pathIn_bind h _ _ _ ⟨wireCircuit_plain 1 (by decide) _ _ _ _ _ _ _,trivial⟩ (ih _ _)

/-- UNTESTED. The folded chain is plain along every path. -/
theorem foldChainM_plain (h : Hash) (l tree lf c : Nat) (es : List Node) :
    ∀ n st x, PathIn h Plain (foldChainM l tree lf c es st n x) := by
  intro n
  induction n with
  | zero => intro st x; exact pathIn_pure h _ _
  | succ n ih =>
    intro st x
    simp only [foldChainM]
    exact pathIn_bind h _ _ _ ⟨wireCircuit_plain 1 (by decide) _ _ _ _ _ _ _,trivial⟩ (ih _ _)

/-- UNTESTED. The final leaf step is plain along every path. -/
theorem leafFinM_plain (h : Hash) (l tree lf : Nat) (ans : BitVec 256) :
    PathIn h Plain (leafFinM l tree lf ans) := by
  unfold leafFinM
  cases DBL l
  · exact pathIn_pure h _ _
  · exact pathIn_bind h _ _ _ ⟨wireRep_plain _ _ _ _ _ _ _,trivial⟩ (pathIn_pure h _ _)

/-- UNTESTED. The leaf routine of the key generation is plain along every path. -/
theorem htLeafM_plain (h : Hash) (l tree lf : Nat) (coefs ds : List Nat) :
    PathIn h Plain (htLeafM l tree lf coefs ds) := by
  unfold htLeafM
  refine pathIn_bind h _ _ _ (pathIn_seqM h _ _ (fun c => by
    refine pathIn_bind h _ _ _ (htChainM_plain h _ _ _ _ _ _ _) ?_
    refine pathIn_bind h _ _ _ (htChainM_plain h _ _ _ _ _ _ _) ?_
    exact pathIn_pure h _ _) _ _) ?_
  refine pathIn_bind h _ _ _ (pathIn_seqM h _ _ (fun c => by
    refine pathIn_bind h _ _ _ (foldChainM_plain h _ _ _ _ _ _ _ _) ?_
    refine pathIn_bind h _ _ _ (foldChainM_plain h _ _ _ _ _ _ _ _) ?_
    exact pathIn_pure h _ _) _ _) ?_
  refine pathIn_bind h _ _ _ ⟨wireCircuit_plain 1 (by decide) _ _ _ _ _ _ _,trivial⟩ ?_
  refine pathIn_bind h _ _ _ (leafFinM_plain h _ _ _ _) ?_
  exact pathIn_pure h _ _

/-- UNTESTED. The repeat stage makes only plain queries. -/
theorem repeats_plain (h : Hash) (p : Startup.Node × Startup.Node) (a : BitVec 256) :
    PathIn h Plain (Pk.repeats p a) := by
  unfold Pk.repeats
  exact pathIn_bind h _ _ _ ⟨repeatQ_plain 0 a,trivial⟩
    (pathIn_bind h _ _ _ ⟨repeatQ_plain 1 _,trivial⟩ (pathIn_pure h _ _))

/-- UNTESTED. The root stage of the key generation makes only plain queries. -/
theorem rootStage_plain (h : Hash) (p : Startup.Node × Startup.Node) :
    PathIn h Plain (Pk.root p) := by
  unfold Pk.root
  exact pathIn_bind h _ _ _ ⟨merge_plain p,trivial⟩ (repeats_plain h p _)

/-- UNTESTED. The key generation plan is plain when its tree part is. -/
theorem kgPlan_plain (h : Hash) (tree : OracleComp HashSpec Pk.Top)
    (ht : PathIn h Plain tree) :
    PathIn h Plain (Pk.kgPlan tree) := by
  unfold Pk.kgPlan
  exact pathIn_bind h _ _ _ ht
    (rootStage_plain h ((evalWithAnswerFn h tree).getD (0, 0)))

/-- UNTESTED. The leaf node of the top layer is plain. -/
theorem fullNode_plain (h : Hash) (i : Nat) (co : List Nat) :
    PathIn h Plain (fullNode i co) := by
  unfold fullNode
  exact pathIn_map h _ _ _ (htLeafM_plain h _ _ _ _ _)

/-- UNTESTED. The preparation step is plain when the coefficient routine is. -/
theorem prepare_plain (h : Hash) (d : Routines)
    (hc : ∀ g, PathIn h Plain (d.coeff g)) (i : Nat) (old : List Nat) :
    PathIn h Plain (d.prepare i old) := by
  unfold Routines.prepare
  split
  · exact hc _
  · exact pathIn_pure h _ _

/-- UNTESTED. The loop of the root routines is plain when its parts are. -/
theorem loop_plain (h : Hash) (d : Routines)
    (hc : ∀ g, PathIn h Plain (d.coeff g))
    (hn : ∀ i co, PathIn h Plain (d.node i co)) :
    ∀ k i co xs, PathIn h Plain (d.loop k i co xs) := by
  intro k
  induction k with
  | zero => intro i co xs; exact pathIn_pure h _ _
  | succ k ih =>
    intro i co xs
    unfold Routines.loop
    exact pathIn_bind h _ _ _ (prepare_plain h d hc i co)
      (pathIn_bind h _ _ _ (hn _ _) (ih _ _ _))

-- `searchTop` is irreducible here, as for `root_unframed_of_search`: a `whnf` of
-- `PathIn h Plain (searchTop xs)` would run the whole symbolic search.
attribute [local irreducible] Alias29.Images.Tree.searchTop in
/-- UNTESTED. The root of the physical signer is plain when its terminal search is. -/
theorem root_plain_of_search (h : Hash) (sk : SecretKey)
    (hs : ∀ xs, PathIn h Plain (searchTop xs)) :
    PathIn h Plain (Alias29.Images.Tree.root sk) := by
  have hc : ∀ g, PathIn h Plain ((topOps sk fullNode).coeff g) := fun g => by
    show PathIn h _ (FieldTree.coefsM _ _ _ g)
    exact coefsM_plain h _ _ _ _
  have hl : PathIn h Plain ((topOps sk fullNode).loop 412 0 [] []) :=
    loop_plain h (topOps sk fullNode) hc (fun i co => fullNode_plain h i co) 412 0 [] []
  unfold Alias29.Images.Tree.root Routines.compute
  exact pathIn_bind h _ _ _ hl (hs _)

section
variable (h : Hash) (c : Ctx) (hc : ∀ k i n a b, Plain (c.ask k i n a b))
include hc

/-- UNTESTED. -/
theorem tipP_plain (k i n : Nat) : PathIn h Plain (tipP c k i n) := by
  unfold tipP
  exact pathIn_bind_all h _ _ _ ⟨hc _ _ _ _ _,trivial⟩ (fun a => pathIn_pure h _ _)

/-- UNTESTED. -/
theorem askP_plain (k i : Nat) (l r : PSt) (p : Nat × Nat) :
    PathIn h Plain (askP c k i l r p) := by
  unfold askP
  exact pathIn_bind_all h _ _ _ ⟨hc _ _ _ _ _,trivial⟩ (fun a => pathIn_pure h _ _)

/-- UNTESTED. -/
theorem tipsP_plain (k i : Nat) :
    ∀ m es, PathIn h Plain (tipsP c k i m es) := by
  intro m
  induction m with
  | zero => intro es; exact pathIn_pure h _ _
  | succ m ih =>
    intro es
    simp only [tipsP]
    exact pathIn_bind_all h _ _ _ (tipP_plain h c hc _ _ _) (fun e => ih _)

/-- UNTESTED. -/
theorem moreP_plain (b n k i : Nat) (l r : PSt) (X Y : List PEnt) :
    ∀ fuel es s q, PathIn h Plain (moreP c b n k i l r X Y fuel es s q) := by
  intro fuel
  induction fuel with
  | zero => intro es s q; exact pathIn_pure h _ _
  | succ fuel ih =>
    intro es s q
    simp only [moreP]
    split
    · exact pathIn_pure h _ _
    · split
      · exact pathIn_bind_all h _ _ _ (askP_plain h c hc _ _ _ _ _) (fun e => ih _ _ _)
      · split
        · exact ih _ _ _
        · exact pathIn_pure h _ _

/-- UNTESTED. -/
theorem useP_plain (k i : Nat) (l r : PSt) (F : List PEnt) :
    ∀ ps es out, PathIn h Plain (useP c k i l r F ps es out) := by
  intro ps
  induction ps with
  | nil => intro es out; exact pathIn_pure h _ _
  | cons p ps ih =>
    intro es out
    simp only [useP]
    split
    · exact ih _ _
    · exact pathIn_bind_all h _ _ _ (askP_plain h c hc _ _ _ _ _) (fun e => ih _ _)

/-- UNTESTED. -/
theorem fillP_plain (b : Nat) (nl nr : PSt → OracleComp HashSpec (Bool × PSt))
    (hl : ∀ s, PathIn h Plain (nl s))
    (hr : ∀ s, PathIn h Plain (nr s)) :
    ∀ fuel hh, PathIn h Plain (fillP b nl nr fuel hh) := by
  intro fuel
  induction fuel with
  | zero => intro hh; simp only [fillP]; exact pathIn_pure h _ _
  | succ fuel ih =>
    intro hh
    simp only [fillP]
    split
    · exact pathIn_pure h _ _
    · split
      · refine pathIn_bind_all h _ _ _ (hl _) ?_
        rintro ⟨ok,l'⟩
        dsimp only
        split
        · exact ih _
        · exact pathIn_pure h _ _
      · refine pathIn_bind_all h _ _ _ (hr _) ?_
        rintro ⟨ok,r'⟩
        dsimp only
        split
        · exact ih _
        · exact pathIn_pure h _ _

/-- UNTESTED. -/
theorem nextP_plain : ∀ (t : Tr) (k i : Nat) (st : PSt),
    PathIn h Plain (nextP c t k i st) := by
  intro t
  induction t with
  | tip r =>
    intro k i st
    cases st with
    | tip es =>
      simp only [nextP]
      split
      · exact pathIn_bind_all h _ _ _ (tipP_plain h c hc _ _ _) (fun e => pathIn_pure h _ _)
      · exact pathIn_pure h _ _
    | join es l r' s q => simp only [nextP]; exact pathIn_pure h _ _
  | join b n tl tr ihl ihr =>
    intro k i st
    cases st with
    | tip es => simp only [nextP]; exact pathIn_pure h _ _
    | join es l r s q =>
      simp only [nextP]
      split
      · refine pathIn_bind_all h _ _ _
          (fillP_plain h c hc b _ _ (fun s => ihl _ _ s) (fun s => ihr _ _ s) _ _) ?_
        rintro ⟨ok,hh⟩
        dsimp only
        split
        · exact pathIn_bind_all h _ _ _ (askP_plain h c hc _ _ _ _ _) (fun e => pathIn_pure h _ _)
        · exact pathIn_pure h _ _
      · exact pathIn_pure h _ _

/-- UNTESTED. -/
theorem batchP_plain : ∀ (t : Tr) (k i : Nat) (st : PSt),
    PathIn h Plain (batchP c t k i st) := by
  intro t
  induction t with
  | tip r =>
    intro k i st
    cases st with
    | tip es =>
      simp only [batchP]
      exact pathIn_bind_all h _ _ _ (tipsP_plain h c hc _ _ _ _) (fun es => pathIn_pure h _ _)
    | join es l r' s q => simp only [batchP]; exact pathIn_pure h _ _
  | join b n tl tr ihl ihr =>
    intro k i st
    cases st with
    | tip es => simp only [batchP]; exact pathIn_pure h _ _
    | join es l r s q =>
      simp only [batchP]
      refine pathIn_bind_all h _ _ _ (ihl _ _ _) ?_
      rintro ⟨l1,nl,ul⟩
      refine pathIn_bind_all h _ _ _ (ihr _ _ _) ?_
      rintro ⟨r1,nr,ur⟩
      refine pathIn_bind_all h _ _ _ (moreP_plain h c hc _ _ _ _ _ _ _ _ _ _ _ _) ?_
      intro F
      refine pathIn_bind_all h _ _ _ (useP_plain h c hc _ _ _ _ _ _ _ _) ?_
      rintro ⟨es1,out⟩
      exact pathIn_pure h _ _

/-- UNTESTED. The search of the program asks only plain queries when the context does. -/
theorem searchP_plain : ∀ (t : Tr) (k : Nat),
    PathIn h Plain (searchP c t k) := by
  intro t k
  cases t with
  | tip r => simp only [searchP]; exact pathIn_pure h _ _
  | join b n tl tr =>
    simp only [searchP]
    refine pathIn_bind_all h _ _ _
      (fillP_plain h c hc b _ _ (fun s => nextP_plain h c hc tl _ _ s)
        (fun s => nextP_plain h c hc tr _ _ s) _ _) ?_
    rintro ⟨u,hh⟩
    dsimp only
    split
    · exact pathIn_pure h _ _
    · refine pathIn_bind_all h _ _ _ (batchP_plain h c hc _ _ _ _) ?_
      rintro ⟨l,u1,ul⟩
      refine pathIn_bind_all h _ _ _ (batchP_plain h c hc _ _ _ _) ?_
      rintro ⟨r,u2,ur⟩
      exact pathIn_pure h _ _
end

/-- UNTESTED. The context of the tree has plain queries (circuit queries). -/
theorem htCtx_ask_plain (l tree : Nat) (nds : List Node) :
    ∀ k i n a b, Plain ((htCtx l tree nds).ask k i n a b) := by
  intro k i n a b
  show Plain (wireHN l tree i (k - 1) n a b)
  unfold wireHN
  exact wireCircuit_plain 1 (by decide) KIND_H_HT l tree i (k - 1) n [a, b]

-- As for `searchTop_unframed`: the search, its shape and its context are irreducible, so the
-- only unfolding is that of `searchTop`, done by `rw`.
attribute [local irreducible] Alias29.Images.Tree.searchTop FieldTree.Sr.searchP
  FieldTree.Sr.htShape FieldTree.Sr.htCtx in
/-- UNTESTED. The terminal search of the physical signer is plain. -/
theorem searchTop_plain (h : Hash) (xs : List Value) :
    PathIn h Plain (searchTop xs) := by
  have H : PathIn h Plain (searchP (htCtx 3 0 (xs.map toNode)) (htShape 3) 9) :=
    searchP_plain h (htCtx 3 0 (xs.map toNode)) (htCtx_ask_plain 3 0 (xs.map toNode)) (htShape 3) 9
  have H2 := pathIn_map h Plain (Option.map (Picked.mk xs)) _ H
  rw [searchTop]
  exact H2

attribute [local irreducible] Alias29.Images.Tree.searchTop in
/-- UNTESTED. The root of the physical signer is plain, with no premise. -/
theorem root_plain (h : Hash) (sk : SecretKey) :
    PathIn h Plain (Alias29.Images.Tree.root sk) :=
  root_plain_of_search h sk (fun xs => searchTop_plain h xs)

/-- UNTESTED. The ideal plan of the key generation makes only plain queries. -/
theorem kgPlan_publicTree_plain (G : Hash) (sk : SecretKey) :
    PathIn G Plain (Pk.kgPlan (publicTree sk)) :=
  kgPlan_plain G _ (by unfold publicTree; exact pathIn_map G _ _ _ (root_plain G sk))

#print axioms plain_of_mk
#print axioms merge_plain
#print axioms repeatQ_plain
#print axioms prf_plain
#print axioms htChainM_plain
#print axioms foldChainM_plain
#print axioms htLeafM_plain
#print axioms repeats_plain
#print axioms rootStage_plain
#print axioms kgPlan_plain
#print axioms root_plain_of_search
#print axioms nextP_plain
#print axioms searchP_plain
#print axioms htCtx_ask_plain
#print axioms searchTop_plain
#print axioms root_plain
#print axioms kgPlan_publicTree_plain
end
end Short2755.Primary.RootGame.Alias29.External.Projection
