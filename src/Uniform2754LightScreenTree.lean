import Uniform2754LightScreenLeaf
import Alias29SrExecution

/-! UNTESTED. The search of the tree is unframed.

`searchP c t k` asks only through `c.ask`. If every `c.ask k i n a b` is an unframed query, then `tipP`, `askP`, `fillP`, `nextP`, `tipsP`, `moreP`, `useP`, `batchP` and `searchP` are unframed
along every answer path (all function arguments of `fillP` are covered by a premise on every state). For `htCtx`, `ask` is `wireHN`, a circuit query, so it holds (`htCtx_ask_unframed`). With
`ScreenLeaf` this gives the root of the physical signer unframed with no premise left (`root_unframed`). The `bgs` contexts (`ftsCtx`) are not used by the signer tree and are not traced. -/
namespace Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open _root_.Alias29.Images _root_.Alias29.Images.Tree _root_.Alias29.Images.FieldTree
open _root_.Alias29.Images.FieldTree.Sr
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 400000

/-- UNTESTED. A bind whose head and every continuation are on the path. -/
theorem pathIn_bind_all {A B : Type} (h : Hash) (S : Query → Prop) (p : OracleComp HashSpec A)
    (k : A → OracleComp HashSpec B) (hp : PathIn h S p) (hk : ∀ a, PathIn h S (k a)) :
    PathIn h S (p >>= k) :=
  pathIn_bind h S p k hp (hk _)

section
variable (h : Hash) (c : Ctx) (hc : ∀ k i n a b, frame (c.ask k i n a b) = none)
include hc

/-- UNTESTED. -/
theorem tipP_unframed (k i n : Nat) : PathIn h (fun q => frame q = none) (tipP c k i n) := by
  unfold tipP
  exact pathIn_bind_all h _ _ _ ⟨hc _ _ _ _ _,trivial⟩ (fun a => pathIn_pure h _ _)

/-- UNTESTED. -/
theorem askP_unframed (k i : Nat) (l r : PSt) (p : Nat × Nat) :
    PathIn h (fun q => frame q = none) (askP c k i l r p) := by
  unfold askP
  exact pathIn_bind_all h _ _ _ ⟨hc _ _ _ _ _,trivial⟩ (fun a => pathIn_pure h _ _)

/-- UNTESTED. -/
theorem tipsP_unframed (k i : Nat) :
    ∀ m es, PathIn h (fun q => frame q = none) (tipsP c k i m es) := by
  intro m
  induction m with
  | zero => intro es; exact pathIn_pure h _ _
  | succ m ih =>
    intro es
    simp only [tipsP]
    exact pathIn_bind_all h _ _ _ (tipP_unframed h c hc _ _ _) (fun e => ih _)

/-- UNTESTED. -/
theorem moreP_unframed (b n k i : Nat) (l r : PSt) (X Y : List PEnt) :
    ∀ fuel es s q, PathIn h (fun q => frame q = none) (moreP c b n k i l r X Y fuel es s q) := by
  intro fuel
  induction fuel with
  | zero => intro es s q; exact pathIn_pure h _ _
  | succ fuel ih =>
    intro es s q
    simp only [moreP]
    split
    · exact pathIn_pure h _ _
    · split
      · exact pathIn_bind_all h _ _ _ (askP_unframed h c hc _ _ _ _ _) (fun e => ih _ _ _)
      · split
        · exact ih _ _ _
        · exact pathIn_pure h _ _

/-- UNTESTED. -/
theorem useP_unframed (k i : Nat) (l r : PSt) (F : List PEnt) :
    ∀ ps es out, PathIn h (fun q => frame q = none) (useP c k i l r F ps es out) := by
  intro ps
  induction ps with
  | nil => intro es out; exact pathIn_pure h _ _
  | cons p ps ih =>
    intro es out
    simp only [useP]
    split
    · exact ih _ _
    · exact pathIn_bind_all h _ _ _ (askP_unframed h c hc _ _ _ _ _) (fun e => ih _ _)

omit hc in
/-- UNTESTED. -/
theorem fillP_unframed (b : Nat) (nl nr : PSt → OracleComp HashSpec (Bool × PSt))
    (hl : ∀ s, PathIn h (fun q => frame q = none) (nl s))
    (hr : ∀ s, PathIn h (fun q => frame q = none) (nr s)) :
    ∀ fuel hh, PathIn h (fun q => frame q = none) (fillP b nl nr fuel hh) := by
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
theorem nextP_unframed : ∀ (t : Tr) (k i : Nat) (st : PSt),
    PathIn h (fun q => frame q = none) (nextP c t k i st) := by
  intro t
  induction t with
  | tip r =>
    intro k i st
    cases st with
    | tip es =>
      simp only [nextP]
      split
      · exact pathIn_bind_all h _ _ _ (tipP_unframed h c hc _ _ _) (fun e => pathIn_pure h _ _)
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
          (fillP_unframed h b _ _ (fun s => ihl _ _ s) (fun s => ihr _ _ s) _ _) ?_
        rintro ⟨ok,hh⟩
        dsimp only
        split
        · exact pathIn_bind_all h _ _ _ (askP_unframed h c hc _ _ _ _ _) (fun e => pathIn_pure h _ _)
        · exact pathIn_pure h _ _
      · exact pathIn_pure h _ _

/-- UNTESTED. -/
theorem batchP_unframed : ∀ (t : Tr) (k i : Nat) (st : PSt),
    PathIn h (fun q => frame q = none) (batchP c t k i st) := by
  intro t
  induction t with
  | tip r =>
    intro k i st
    cases st with
    | tip es =>
      simp only [batchP]
      exact pathIn_bind_all h _ _ _ (tipsP_unframed h c hc _ _ _ _) (fun es => pathIn_pure h _ _)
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
      refine pathIn_bind_all h _ _ _ (moreP_unframed h c hc _ _ _ _ _ _ _ _ _ _ _ _) ?_
      intro F
      refine pathIn_bind_all h _ _ _ (useP_unframed h c hc _ _ _ _ _ _ _ _) ?_
      rintro ⟨es1,out⟩
      exact pathIn_pure h _ _

/-- UNTESTED. The search of the program asks only unframed queries when the context does. -/
theorem searchP_unframed : ∀ (t : Tr) (k : Nat),
    PathIn h (fun q => frame q = none) (searchP c t k) := by
  intro t k
  cases t with
  | tip r => simp only [searchP]; exact pathIn_pure h _ _
  | join b n tl tr =>
    simp only [searchP]
    refine pathIn_bind_all h _ _ _
      (fillP_unframed h b _ _ (fun s => nextP_unframed h c hc tl _ _ s)
        (fun s => nextP_unframed h c hc tr _ _ s) _ _) ?_
    rintro ⟨u,hh⟩
    dsimp only
    split
    · exact pathIn_pure h _ _
    · refine pathIn_bind_all h _ _ _ (batchP_unframed h c hc _ _ _ _) ?_
      rintro ⟨l,u1,ul⟩
      refine pathIn_bind_all h _ _ _ (batchP_unframed h c hc _ _ _ _) ?_
      rintro ⟨r,u2,ur⟩
      exact pathIn_pure h _ _
end

/-- UNTESTED. The context of the tree has unframed queries (circuit queries). -/
theorem htCtx_ask_unframed (l tree : Nat) (nds : List Node) :
    ∀ k i n a b, frame ((htCtx l tree nds).ask k i n a b) = none := by
  intro k i n a b
  show frame (wireHN l tree i (k - 1) n a b) = none
  unfold wireHN
  exact wireCircuit_unframed 1 (by decide) KIND_H_HT l tree i (k - 1) n [a, b]

-- `PathIn` is a recursor over the program, so a `whnf` of `PathIn h S (searchP ...)` runs the
-- whole symbolic search (`fillP`, `nextP`, `tipP` over `htShape 3`). The search, its shape and its
-- context are irreducible here, so the only unfolding is that of `searchTop`, done by `rw`.
attribute [local irreducible] Alias29.Images.Tree.searchTop FieldTree.Sr.searchP
  FieldTree.Sr.htShape FieldTree.Sr.htCtx in
/-- UNTESTED. The terminal search of the physical signer is unframed. -/
theorem searchTop_unframed (h : Hash) (xs : List Value) :
    PathIn h (fun q => frame q = none) (searchTop xs) := by
  have H : PathIn h (fun q => frame q = none) (searchP (htCtx 3 0 (xs.map toNode)) (htShape 3) 9) :=
    searchP_unframed h (htCtx 3 0 (xs.map toNode)) (htCtx_ask_unframed 3 0 (xs.map toNode)) (htShape 3) 9
  have H2 := pathIn_map h (fun q => frame q = none) (Option.map (Picked.mk xs)) _ H
  rw [searchTop]
  exact H2

attribute [local irreducible] Alias29.Images.Tree.searchTop in
/-- UNTESTED. The root of the physical signer is unframed, with no premise. -/
theorem root_unframed (h : Hash) (sk : SecretKey) :
    PathIn h (fun q => frame q = none) (Alias29.Images.Tree.root sk) :=
  root_unframed_of_search h sk (fun xs => searchTop_unframed h xs)

#print axioms searchP_unframed
#print axioms searchTop_unframed
#print axioms root_unframed
end
end Short2755.Primary.RootGame.Alias29.External.Projection
