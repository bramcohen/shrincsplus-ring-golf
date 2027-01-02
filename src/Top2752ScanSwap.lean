import Top2752ScanOmega
import Top2752ScanNode
import HashSwap

/-!
# The swap split of the keygen allowance and the tape it feeds

Statement and proofs; built by the lead before landing.

New module (step 2 of docs/reduction/KeygenUsual.md, and the tape `τ` of
`Top2752ScanTape`).

* Coordinates. `Sub p` indexes the raw 120-bit child values stored in `sample p` (at a join: its
  `C + C` values, left first, then those of the two subtrees); `coord p : (sample p).Ω ≃
  (Sub p → Fin 2^120)` and `coordExp : experiment.Ω × Hi ≃ (Sub tree → Fin 2^120)` (the root
  values from labels and high bits by `rootValues`). `lab p j` names the heap node and entry of
  each coordinate; `labPos : Sub tree ≃ PosLow`, the positions `⟨c, k⟩` with `2 ≤ c < 824`,
  `k < capAt c`.
* The draws read these coordinates: `draws_value`.
* Positions `Pos capN` (`Alias29.Swap.Pos` over `Nd = Fin 824`, `capN c = capAt c`), with the
  node classifier `nodeOf q` (`scanNode` into `Fin 824`, `nodeOf_some`).
  `Rest D := (D → BitVec 256) × (Pos capN → Fin 2^136) × (PosTop → Fin 2^120)` (the table, the
  high 136 bits of every position, and the low bits of the positions of nodes 0 and 1).
  `pack D : Omega (Rest D) ≃ (D → BitVec 256) × Pad`, `Pad := Pos capN → BitVec 256`.
* `swapSplit D p := (Alias29.Swap.equiv D nodeOf capN p).trans (pack D).symm`, the `split` of
  `Local.allowance_budget`, for any program `p`; `split_fed` / `split_unfed` are
  `Alias29.Swap.fed` / `unfed` for it, with tape `padVal D ω := (pack D ω).2`.
* The tape `tau D ω c k` (`padVal` at `⟨c, k⟩`, 0 off the positions). `tau_low`: for every site
  `i` (join `j = i + 1`, child length `C`) and coordinate `a` of its draw, the draw value is the
  low 120 bits of `tau D ω (2 * j) a` for `a < C` and of `tau D ω (2 * j + 1) (a - C)` otherwise
  (the `Child.ordered` index: left list first, no reordering).
-/

namespace Uniform2752.Top.Allowance
open Trees TreeCost RootRead Finset ShrincsGolf
set_option autoImplicit false
noncomputable section

/-! ### Coordinates of a sample -/

/-- The raw values stored in `sample p`. -/
def Sub : Shape → Type
  | .leaf _ => Empty
  | .join _ C _ a b => (Fin C ⊕ Fin C) ⊕ (Sub a ⊕ Sub b)

instance subFintype : (p : Shape) → Fintype (Sub p)
  | .leaf _ => inferInstanceAs (Fintype Empty)
  | .join _ C _ a b =>
    let _ := subFintype a
    let _ := subFintype b
    inferInstanceAs (Fintype ((Fin C ⊕ Fin C) ⊕ (Sub a ⊕ Sub b)))

instance subDecEq : (p : Shape) → DecidableEq (Sub p)
  | .leaf _ => inferInstanceAs (DecidableEq Empty)
  | .join _ C _ a b =>
    let _ := subDecEq a
    let _ := subDecEq b
    inferInstanceAs (DecidableEq ((Fin C ⊕ Fin C) ⊕ (Sub a ⊕ Sub b)))

theorem sample_leaf_Ω (n : ℕ) : (sample (.leaf n)).Ω = Unit := by rw [sample]; rfl

/-- A sample as its raw values. -/
def coord : (p : Shape) → p.valid = true → ((sample p).Ω ≃ (Sub p → Fin (2 ^ 120)))
  | .leaf n, _ =>
    (Equiv.cast (sample_leaf_Ω n)).trans
      { toFun := fun _ e => e.elim
        invFun := fun _ => ()
        left_inv := fun _ => rfl
        right_inv := fun _ => funext fun e => e.elim }
  | .join m C T a b, h =>
    (Equiv.cast (sample_join_Ω (valid_join h).1)).trans
      (((finSumFinEquiv.symm.arrowCongr (Equiv.refl _)).prodCongr
          ((coord a (valid_join h).2.1).prodCongr (coord b (valid_join h).2.2))).trans
        (((Equiv.refl _).prodCongr (Equiv.sumArrowEquivProdArrow _ _ _).symm).trans
          (Equiv.sumArrowEquivProdArrow _ _ _).symm))

theorem coord_inl {m C T : ℕ} {a b : Shape} (h : (Shape.join m C T a b).valid = true)
    (ω : (sample (.join m C T a b)).Ω) (x : Fin C ⊕ Fin C) :
    coord (.join m C T a b) h ω (.inl x) =
      (cast (sample_join_Ω (valid_join h).1) ω).1 (finSumFinEquiv x) := rfl

theorem coord_left {m C T : ℕ} {a b : Shape} (h : (Shape.join m C T a b).valid = true)
    (ω : (sample (.join m C T a b)).Ω) (s : Sub a) :
    coord (.join m C T a b) h ω (.inr (.inl s)) =
      coord a (valid_join h).2.1 (cast (sample_join_Ω (valid_join h).1) ω).2.1 s := rfl

theorem coord_right {m C T : ℕ} {a b : Shape} (h : (Shape.join m C T a b).valid = true)
    (ω : (sample (.join m C T a b)).Ω) (s : Sub b) :
    coord (.join m C T a b) h ω (.inr (.inr s)) =
      coord b (valid_join h).2.2 (cast (sample_join_Ω (valid_join h).1) ω).2.2 s := rfl

theorem childLen_follow_leaf (n : ℕ) (path : List Bool) :
    Shape.childLen (Shape.follow (.leaf n) path) = 0 := by
  cases path <;> rfl

/-- The coordinate of value `x` of the join reached by `path`. -/
def subAt : (p : Shape) → (path : List Bool) →
    Fin (Shape.childLen (Shape.follow p path) + Shape.childLen (Shape.follow p path)) → Sub p
  | .leaf n, path, x => False.elim (by
      have h0 := childLen_follow_leaf n path
      have := x.isLt
      omega)
  | .join _ _ _ _ _, [], x => .inl (finSumFinEquiv.symm x)
  | .join _ _ _ a _, false :: r, x => .inr (.inl (subAt a r x))
  | .join _ _ _ _ b, true :: r, x => .inr (.inr (subAt b r x))

/-- The regrouping at a path reads the coordinates. -/
theorem cut_coord : ∀ (p : Shape) (h : p.valid = true) (path : List Bool) (ω : (sample p).Ω)
    (x : Fin (Shape.childLen (Shape.follow p path) + Shape.childLen (Shape.follow p path))),
    ((cut p h path).e ω).2 x = coord p h ω (subAt p path x)
  | .leaf n, _, path, _, x => False.elim (by
      have h0 := childLen_follow_leaf n path
      have := x.isLt
      omega)
  | .join m C T a b, h, [], ω, x => by
    have e := finSumFinEquiv.apply_symm_apply (show Fin (C + C) from x)
    exact (congrArg (cast (sample_join_Ω (valid_join h).1) ω).1 e).symm
  | .join m C T a b, h, false :: r, ω, x =>
    cut_coord a (valid_join h).2.1 r (cast (sample_join_Ω (valid_join h).1) ω).2.1 x
  | .join m C T a b, h, true :: r, ω, x =>
    cut_coord b (valid_join h).2.2 r (cast (sample_join_Ω (valid_join h).1) ω).2.2 x

/-! ### The experiment's coordinates -/

theorem tree_eq : tree = .join modulus size 1 westShape eastShape := rfl

/-- The experiment with the root high bits, as raw values. -/
def coordExp : experiment.Ω × Hi ≃ (Sub tree → Fin (2 ^ 120)) :=
  ({ toFun := fun x => ((x.1.1, x.2), (x.1.2.1, x.1.2.2))
     invFun := fun y => ((y.1.1, y.2.1, y.2.2), y.1.2)
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl } :
      experiment.Ω × Hi ≃ (Lists × Hi) × ((sample westShape).Ω × (sample eastShape).Ω)).trans
    (((rootValues.trans (finSumFinEquiv.symm.arrowCongr (Equiv.refl _))).prodCongr
        ((coord westShape west_valid).prodCongr (coord eastShape east_valid))).trans
      (((Equiv.refl _).prodCongr (Equiv.sumArrowEquivProdArrow _ _ _).symm).trans
        (Equiv.sumArrowEquivProdArrow _ _ _).symm))

theorem coordExp_root (e : experiment.Ω) (hi : Hi) (x : Fin size ⊕ Fin size) :
    coordExp (e, hi) (show Sub tree from .inl x) = rootValues (e.1, hi) (finSumFinEquiv x) := rfl

/-- The coordinate of value `x` of the join reached by a nonempty `path`. -/
def subExp : (path : List Bool) →
    Fin (Shape.childLen (Shape.follow tree path) + Shape.childLen (Shape.follow tree path)) →
      Sub tree
  | [], x => show (Fin size ⊕ Fin size) ⊕ (Sub westShape ⊕ Sub eastShape) from
      .inl (finSumFinEquiv.symm x)
  | false :: r, x => show (Fin size ⊕ Fin size) ⊕ (Sub westShape ⊕ Sub eastShape) from
      .inr (.inl (subAt westShape r x))
  | true :: r, x => show (Fin size ⊕ Fin size) ⊕ (Sub westShape ⊕ Sub eastShape) from
      .inr (.inr (subAt eastShape r x))

theorem expCut_coord : ∀ (path : List Bool) (hp : path ≠ []) (e : experiment.Ω) (hi : Hi)
    (x : Fin (Shape.childLen (Shape.follow tree path) + Shape.childLen (Shape.follow tree path))),
    ((expCut path hp).e e).2 x = coordExp (e, hi) (subExp path x)
  | [], hp, _, _, _ => absurd rfl hp
  | false :: r, _, e, _, x => cut_coord westShape west_valid r e.2.1 x
  | true :: r, _, e, _, x => cut_coord eastShape east_valid r e.2.2 x

theorem subExp_nil (x : Fin (Shape.childLen (Shape.follow tree []) +
    Shape.childLen (Shape.follow tree []))) :
    subExp [] x = show Sub tree from .inl (finSumFinEquiv.symm x) := rfl

/-- The coordinate of value `a` of site `i`. -/
def siteSub (i : Site) (a : Fin ((spec i).child + (spec i).child)) : Sub tree :=
  if h : i.val = 0 then
    have hc : (spec i).child = size := by
      have : i = 0 := Fin.ext h
      subst this; rfl
    subExp [] (finCongr (by rw [hc]; rfl) a)
  else subExp (heapPath (i.val + 1)) (finCongr (by rw [childLen_heap i]) a)

variable (R : Type) [Fintype R] [Nonempty R]

/-- The root branch of `draws`. -/
def drawRoot (i : Site) (h : i.val = 0) : Draw (Omega R) i :=
  have hc : size = (spec i).child := by
    have : i = 0 := Fin.ext h
    subst this; rfl
  have := sample_nonempty westShape west_valid
  have := sample_nonempty eastShape east_valid
  mkDraw i _ (valuesCongr hc (rootSplit R))

/-- The branch of `draws` below the root. -/
def drawLow (i : Site) (h : ¬ i.val = 0) : Draw (Omega R) i :=
  let c := expCut (heapPath (i.val + 1)) (heapPath_ne (by omega))
  let _ := c.fin
  have := c.ne
  mkDraw i _ (valuesCongr (childLen_heap i) (outer R c))

theorem draws_root (i : Site) (h : i.val = 0) : draws R i = drawRoot R i h := by
  unfold draws; rw [dif_pos h]; rfl

theorem draws_low (i : Site) (h : ¬ i.val = 0) : draws R i = drawLow R i h := by
  unfold draws; rw [dif_neg h]; rfl

theorem draw_val_congr {Ω : Type} {i : Site} {d d' : Draw Ω i} (e : d = d') (ω : Ω)
    (a : Fin d.addresses) :
    ((d.split ω).2 a).val = ((d'.split ω).2 (Fin.cast (by rw [e]) a)).val := by
  subst e; rfl

/-- Each draw reads the experiment's coordinates. -/
theorem draws_value (i : Site) (ω : Omega R) (a : Fin ((spec i).child + (spec i).child)) :
    (((draws R i).split ω).2 (Fin.cast (draws_addresses R i).symm a)).val =
      (coordExp (ω.1, ω.2.1) (siteSub i a)).val := by
  by_cases h : i.val = 0
  · rw [draw_val_congr (draws_root R i h), siteSub, dif_pos h]
    dsimp only
    rw [subExp_nil, coordExp_root]
    erw [Equiv.apply_symm_apply]
    rfl
  · rw [draw_val_congr (draws_low R i h), siteSub, dif_neg h]
    have := expCut_coord (heapPath (i.val + 1)) (heapPath_ne (by omega)) ω.1 ω.2.1
      (finCongr (by rw [childLen_heap i]) a)
    rw [← this]
    rfl

/-! ### Heap labels of the coordinates -/

open Alias29.U2752.Top (capAt)

/-- The heap node and entry of each coordinate of `sample p`, with `p` at heap node `j`. -/
def lab : (p : Shape) → ℕ → Sub p → ℕ × ℕ
  | .leaf _, _, s => (show Empty from s).elim
  | .join _ C _ a b, j, s =>
    match (show (Fin C ⊕ Fin C) ⊕ (Sub a ⊕ Sub b) from s) with
    | .inl (.inl k) => (2 * j, k.val)
    | .inl (.inr k) => (2 * j + 1, k.val)
    | .inr (.inl s) => lab a (2 * j) s
    | .inr (.inr s) => lab b (2 * j + 1) s

/-- `p` sits at heap node `j`: joins in `1..411` with children of width `capAt`, tips in
`412..823`. -/
def fitsAt : Shape → ℕ → Bool
  | .leaf _, j => decide (412 ≤ j ∧ j < 824)
  | .join _ C _ a b, j =>
    decide (1 ≤ j ∧ j < 412 ∧ capAt (2 * j) = C ∧ capAt (2 * j + 1) = C) && fitsAt a (2 * j) &&
      fitsAt b (2 * j + 1)

set_option maxRecDepth 16000 in
theorem fits_tree : fitsAt tree 1 = true := by decide +kernel

theorem fits_join {m C T : ℕ} {a b : Shape} {j : ℕ} (h : fitsAt (.join m C T a b) j = true) :
    (1 ≤ j ∧ j < 412 ∧ capAt (2 * j) = C ∧ capAt (2 * j + 1) = C) ∧ fitsAt a (2 * j) = true ∧
      fitsAt b (2 * j + 1) = true := by
  simp only [fitsAt, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem div_pow_succ_le (c t : ℕ) : c / 2 ^ (t + 1) ≤ c / 2 :=
  Nat.div_le_div_left (by have := Nat.one_le_two_pow (n := t); rw [pow_succ]; omega) (by decide)

theorem div_pow_step (c t j : ℕ) (h : c / 2 ^ (t + 1) = 2 * j) : c / 2 ^ (t + 1 + 1) = j := by
  rw [pow_succ, ← Nat.div_div_eq_div_mul, h]; omega

theorem div_pow_step' (c t j : ℕ) (h : c / 2 ^ (t + 1) = 2 * j + 1) : c / 2 ^ (t + 1 + 1) = j := by
  rw [pow_succ, ← Nat.div_div_eq_div_mul, h]; omega

/-- Node, entry bound and ancestry of every coordinate. -/
theorem lab_spec : ∀ (p : Shape) (j : ℕ), fitsAt p j = true → ∀ s : Sub p,
    (lab p j s).1 < 824 ∧ (lab p j s).2 < capAt (lab p j s).1 ∧ ∃ t, (lab p j s).1 / 2 ^ (t + 1) = j
  | .leaf _, _, _, s => (show Empty from s).elim
  | .join m C T a b, j, hf, s => by
    obtain ⟨⟨h1, h2, ha, hb⟩, fa, fb⟩ := fits_join hf
    rcases s with (k | k) | (s | s)
    · refine ⟨by show 2 * j < 824; omega, by show k.val < capAt (2 * j); rw [ha]; exact k.isLt,
        0, by show 2 * j / 2 ^ (0 + 1) = j; omega⟩
    · refine ⟨by show 2 * j + 1 < 824; omega,
        by show k.val < capAt (2 * j + 1); rw [hb]; exact k.isLt, 0,
        by show (2 * j + 1) / 2 ^ (0 + 1) = j; omega⟩
    · obtain ⟨l1, l2, t, l3⟩ := lab_spec a (2 * j) fa s
      exact ⟨l1, l2, t + 1, div_pow_step _ t j l3⟩
    · obtain ⟨l1, l2, t, l3⟩ := lab_spec b (2 * j + 1) fb s
      exact ⟨l1, l2, t + 1, div_pow_step' _ t j l3⟩

theorem sib_false (c u v j : ℕ) (hj : 1 ≤ j) (hu : c / 2 ^ u = 2 * j)
    (hv : c / 2 ^ v = 2 * j + 1) : False := by
  rcases Nat.lt_trichotomy u v with h | h | h
  · have e : c / 2 ^ v = c / 2 ^ u / 2 ^ (v - u) := by
      rw [Nat.div_div_eq_div_mul, ← pow_add]; congr 2; omega
    rw [hu, hv] at e
    have : 2 * j / 2 ^ (v - u) ≤ 2 * j / 2 :=
      Nat.div_le_div_left (by
        have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 1 ≤ v - u by omega)
        simpa using this) (by decide)
    omega
  · subst h; omega
  · have e : c / 2 ^ u = c / 2 ^ v / 2 ^ (u - v) := by
      rw [Nat.div_div_eq_div_mul, ← pow_add]; congr 2; omega
    rw [hu, hv] at e
    have : (2 * j + 1) / 2 ^ (u - v) ≤ (2 * j + 1) / 2 :=
      Nat.div_le_div_left (by
        have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 1 ≤ u - v by omega)
        simpa using this) (by decide)
    omega

/-- Distinct coordinates have distinct labels. -/
theorem lab_inj : ∀ (p : Shape) (j : ℕ), fitsAt p j = true → ∀ s s' : Sub p,
    lab p j s = lab p j s' → s = s'
  | .leaf _, _, _, s, _, _ => (show Empty from s).elim
  | .join m C T a b, j, hf, s, s', e => by
    obtain ⟨⟨h1, h2, ha, hb⟩, fa, fb⟩ := fits_join hf
    have sa := lab_spec a (2 * j) fa
    have sb := lab_spec b (2 * j + 1) fb
    rcases s with (k | k) | (s | s) <;> rcases s' with (k' | k') | (s' | s') <;>
      (have e1 := congrArg Prod.fst e; have e2 := congrArg Prod.snd e; simp only [lab] at e1 e2)
    · exact congrArg (fun x => Sum.inl (Sum.inl x)) (Fin.ext e2)
    · omega
    · obtain ⟨-, -, t, ht⟩ := sa s'; rw [← e1] at ht
      have := div_pow_succ_le (2 * j) t; omega
    · obtain ⟨-, -, t, ht⟩ := sb s'; rw [← e1] at ht
      have := div_pow_succ_le (2 * j) t; omega
    · omega
    · exact congrArg (fun x => Sum.inl (Sum.inr x)) (Fin.ext e2)
    · obtain ⟨-, -, t, ht⟩ := sa s'; rw [← e1] at ht
      have := div_pow_succ_le (2 * j + 1) t; omega
    · obtain ⟨-, -, t, ht⟩ := sb s'; rw [← e1] at ht
      have := div_pow_succ_le (2 * j + 1) t; omega
    · obtain ⟨-, -, t, ht⟩ := sa s; rw [e1] at ht
      have := div_pow_succ_le (2 * j) t; omega
    · obtain ⟨-, -, t, ht⟩ := sa s; rw [e1] at ht
      have := div_pow_succ_le (2 * j + 1) t; omega
    · exact congrArg (fun x => Sum.inr (Sum.inl x)) (lab_inj a (2 * j) fa s s' (Prod.ext e1 e2))
    · obtain ⟨-, -, t, ht⟩ := sa s; obtain ⟨-, -, t', ht'⟩ := sb s'
      rw [e1] at ht
      exact (sib_false _ _ _ j h1 ht ht').elim
    · obtain ⟨-, -, t, ht⟩ := sb s; rw [e1] at ht
      have := div_pow_succ_le (2 * j) t; omega
    · obtain ⟨-, -, t, ht⟩ := sb s; rw [e1] at ht
      have := div_pow_succ_le (2 * j + 1) t; omega
    · obtain ⟨-, -, t, ht⟩ := sb s; obtain ⟨-, -, t', ht'⟩ := sa s'
      rw [e1] at ht
      exact (sib_false _ _ _ j h1 ht' ht).elim
    · exact congrArg (fun x => Sum.inr (Sum.inr x)) (lab_inj b (2 * j + 1) fb s s' (Prod.ext e1 e2))

/-! ### Positions -/

/-- Heap nodes. -/
abbrev Nd := Fin 824

/-- Positions per node: `capAt`. -/
def capN (c : Nd) : ℕ := capAt c.val

/-- The scan node of a query, in `Fin 824`. -/
def nodeOf (q : Query) : Option Nd :=
  (Alias29.U2752.Top.scanNode q).bind fun j => if h : j < 824 then some ⟨j, h⟩ else none

theorem nodeOf_of_scanNode {q : Query} {c : ℕ} (h : Alias29.U2752.Top.scanNode q = some c)
    (hc : c < 824) : nodeOf q = some ⟨c, hc⟩ := by
  simp [nodeOf, h, hc]

theorem scanNode_of_nodeOf {q : Query} {c : Nd} (h : nodeOf q = some c) :
    Alias29.U2752.Top.scanNode q = some c.val := by
  unfold nodeOf at h
  cases e : Alias29.U2752.Top.scanNode q with
  | none => rw [e] at h; simp at h
  | some j =>
    rw [e] at h
    simp only [Option.bind_some] at h
    split at h
    · cases h; rfl
    · simp at h

abbrev Pos := Alias29.Swap.Pos capN

/-- Positions of nodes 0 and 1. -/
abbrev PosTop := (c : Fin 2) × Fin (capAt c.val)

/-- Positions of nodes `2..823`. -/
abbrev PosLow := (c : Fin 822) × Fin (capAt (2 + c.val))

def posSplit : Pos ≃ PosTop ⊕ PosLow :=
  (Equiv.sigmaCongrLeft (β := fun c : Nd => Fin (capN c)) (finSumFinEquiv (m := 2) (n := 822))).symm.trans
    (Equiv.sumSigmaDistrib _)

theorem posSplit_symm_inr (y : PosLow) :
    posSplit.symm (.inr y) = (⟨⟨2 + y.1.val, by omega⟩, y.2⟩ : Pos) := rfl

/-- The coordinate of a low position. -/
def labOut (s : Sub tree) : PosLow :=
  have hs := lab_spec tree 1 fits_tree s
  have h2 : 2 ≤ (lab tree 1 s).1 := by
    obtain ⟨t, ht⟩ := hs.2.2
    have := div_pow_succ_le (lab tree 1 s).1 t
    omega
  ⟨⟨(lab tree 1 s).1 - 2, by omega⟩,
    ⟨(lab tree 1 s).2, by rw [show 2 + ((lab tree 1 s).1 - 2) = (lab tree 1 s).1 by omega]; exact hs.2.1⟩⟩

theorem labOut_fst (s : Sub tree) : 2 + (labOut s).1.val = (lab tree 1 s).1 := by
  have hs := lab_spec tree 1 fits_tree s
  obtain ⟨t, ht⟩ := hs.2.2
  have := div_pow_succ_le (lab tree 1 s).1 t
  show 2 + ((lab tree 1 s).1 - 2) = _
  omega

theorem labOut_snd (s : Sub tree) : (labOut s).2.val = (lab tree 1 s).2 := rfl

theorem labOut_inj : Function.Injective labOut := by
  intro s s' e
  apply lab_inj tree 1 fits_tree
  have h1 : (labOut s).1 = (labOut s').1 := congrArg Sigma.fst e
  have h2 : HEq (labOut s).2 (labOut s').2 := by rw [e]
  have e2 : (labOut s).2.val = (labOut s').2.val := (Fin.heq_ext_iff (by rw [h1])).mp h2
  have e1 : 2 + (labOut s).1.val = 2 + (labOut s').1.val := by rw [h1]
  rw [labOut_fst, labOut_fst] at e1
  rw [labOut_snd, labOut_snd] at e2
  exact Prod.ext e1 e2

/-- The number of coordinates. -/
def subCount : Shape → ℕ
  | .leaf _ => 0
  | .join _ C _ a b => C + C + subCount a + subCount b

theorem natCard_sub : ∀ p : Shape, Nat.card (Sub p) = subCount p
  | .leaf _ => by show Nat.card Empty = 0; simp
  | .join _ C _ a b => by
    show Nat.card ((Fin C ⊕ Fin C) ⊕ (Sub a ⊕ Sub b)) = _
    rw [Nat.card_sum, Nat.card_sum, Nat.card_sum, Nat.card_eq_fintype_card,
      Fintype.card_fin, natCard_sub a, natCard_sub b, subCount]
    omega

set_option maxRecDepth 16000 in
theorem counts : subCount tree = ∑ c : Fin 822, capAt (2 + c.val) := by decide +kernel

theorem natCard_posLow : Nat.card PosLow = ∑ c : Fin 822, capAt (2 + c.val) := by
  rw [Nat.card_sigma]; simp

/-- Coordinates of the experiment and low positions. -/
def labPos : Sub tree ≃ PosLow :=
  Equiv.ofBijective labOut ((Fintype.bijective_iff_injective_and_card labOut).mpr
    ⟨labOut_inj, by rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card, natCard_sub,
      natCard_posLow, counts]⟩)

/-! ### Values, the pack and the split -/

/-- A 256-bit value as its low 120 and high 136 bits. -/
def lowHigh : BitVec 256 ≃ Fin (2 ^ 120) × Fin (2 ^ 136) where
  toFun v := (⟨v.toNat % 2 ^ 120, Nat.mod_lt _ (by positivity)⟩,
    ⟨v.toNat / 2 ^ 120, by
      have := v.isLt
      exact Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact this)⟩)
  invFun x := BitVec.ofNat 256 (x.1.val + 2 ^ 120 * x.2.val)
  left_inv v := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_add_div]
    exact Nat.mod_eq_of_lt v.isLt
  right_inv x := by
    have h1 := x.1.isLt
    have h2 := x.2.isLt
    have hlt : x.1.val + 2 ^ 120 * x.2.val < 2 ^ 256 := by
      have : 2 ^ 120 * x.2.val ≤ 2 ^ 120 * (2 ^ 136 - 1) := Nat.mul_le_mul_left _ (by omega)
      have e : (2 : ℕ) ^ 256 = 2 ^ 120 * 2 ^ 136 := by rw [← pow_add]
      rw [e]
      have : 2 ^ 120 * (2 ^ 136 - 1) + 2 ^ 120 = 2 ^ 120 * (2 : ℕ) ^ 136 := by
        rw [Nat.mul_sub, Nat.mul_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ (by positivity))]
      omega
    ext
    · show (BitVec.ofNat 256 (x.1.val + 2 ^ 120 * x.2.val)).toNat % 2 ^ 120 = x.1.val
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt h1]
    · show (BitVec.ofNat 256 (x.1.val + 2 ^ 120 * x.2.val)).toNat / 2 ^ 120 = x.2.val
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.add_mul_div_left _ _ (by positivity),
        Nat.div_eq_of_lt h1, Nat.zero_add]

theorem lowHigh_symm_low (x : Fin (2 ^ 120) × Fin (2 ^ 136)) :
    (lowHigh.symm x).toNat % 2 ^ 120 = x.1.val :=
  congrArg (fun y => y.1.val) (lowHigh.apply_symm_apply x)

variable (D : Finset Query)

/-- Further randomness: the table, the high bits of every position, the low bits of the
positions of nodes 0 and 1. -/
abbrev Rest := (D → BitVec 256) × (Pos → Fin (2 ^ 136)) × (PosTop → Fin (2 ^ 120))

abbrev Pad := Pos → BitVec 256

/-- The low bits of every position. -/
def lowOf (ω : Omega (Rest D)) : Pos → Fin (2 ^ 120) := fun x =>
  Sum.elim ω.2.2.2.2 (fun y => coordExp (ω.1, ω.2.1) (labPos.symm y)) (posSplit x)

/-- `Omega (Rest D)` as a table and a pad. -/
def pack : Omega (Rest D) ≃ (D → BitVec 256) × Pad :=
  ({ toFun := fun ω => (ω.2.2.1, (ω.2.2.2.2, (ω.1, ω.2.1)), ω.2.2.2.1)
     invFun := fun y => (y.2.1.2.1, y.2.1.2.2, y.1, y.2.2, y.2.1.1)
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl } :
      Omega (Rest D) ≃ (D → BitVec 256) × ((PosTop → Fin (2 ^ 120)) × (experiment.Ω × Hi)) ×
        (Pos → Fin (2 ^ 136))).trans
    ((Equiv.refl _).prodCongr
      ((((Equiv.refl _).prodCongr (coordExp.trans (labPos.arrowCongr (Equiv.refl _)))).trans
          ((Equiv.sumArrowEquivProdArrow _ _ _).symm.trans
            (posSplit.symm.arrowCongr (Equiv.refl _)))).prodCongr (Equiv.refl _) |>.trans
        ((Equiv.arrowProdEquivProdArrow _ _ _).symm.trans
          ((Equiv.refl _).arrowCongr lowHigh.symm))))

/-- The pad of `ω`. -/
def padVal (ω : Omega (Rest D)) : Pad := (pack D ω).2

theorem pack_fst (ω : Omega (Rest D)) : (pack D ω).1 = ω.2.2.1 := rfl

theorem padVal_low (ω : Omega (Rest D)) (x : Pos) :
    (padVal D ω x).toNat % 2 ^ 120 = (lowOf D ω x).val := by
  have e : padVal D ω x = lowHigh.symm (lowOf D ω x, ω.2.2.2.1 x) := by
    unfold padVal lowOf
    show lowHigh.symm (Sum.elim ω.2.2.2.2
      (fun y => coordExp (ω.1, ω.2.1) (labPos.symm y)) (posSplit.symm.symm x), _) = _
    rfl
  rw [e, lowHigh_symm_low]

/-- The split of `Local.allowance_budget`: the swap coupling for the program `p`, then `pack`. -/
def swapSplit {α : Type} (p : OracleComp HashSpec α) :
    (D → BitVec 256) × Pad ≃ Omega (Rest D) :=
  (Alias29.Swap.equiv D nodeOf capN p).trans (pack D).symm

theorem swapSplit_symm {α : Type} (p : OracleComp HashSpec α) (ω : Omega (Rest D)) :
    (swapSplit D p).symm ω = (Alias29.Swap.equiv D nodeOf capN p).symm (pack D ω) := rfl

/-- `Alias29.Swap.fed` for `split`: a fresh query with a slot reads the pad. -/
theorem split_fed {α : Type} (p : OracleComp HashSpec α) (ω : Omega (Rest D))
    {A B : List Query} {q : Query} {x : Pos}
    (eL : Alias29.Swap.hist (Alias29.Swap.tab D ((swapSplit D p).symm ω).1) p [] = A ++ q :: B)
    (hx : Alias29.Swap.slot D nodeOf capN A q = some x) :
    Alias29.Swap.tab D ((swapSplit D p).symm ω).1 q = padVal D ω x := by
  rw [swapSplit_symm] at eL ⊢
  exact Alias29.Swap.fed p (pack D ω) eL hx

/-- `Alias29.Swap.unfed` for `split`: a fresh `D`-query without a slot reads the table. -/
theorem split_unfed {α : Type} (p : OracleComp HashSpec α) (ω : Omega (Rest D))
    {A B : List Query} {q : Query} (hq : q ∈ D)
    (eL : Alias29.Swap.hist (Alias29.Swap.tab D ((swapSplit D p).symm ω).1) p [] = A ++ q :: B)
    (hx : Alias29.Swap.slot D nodeOf capN A q = none) :
    Alias29.Swap.tab D ((swapSplit D p).symm ω).1 q = ω.2.2.1 ⟨q, hq⟩ := by
  rw [swapSplit_symm] at eL ⊢
  exact Alias29.Swap.unfed p (pack D ω) hq eL hx

/-! ### The tape -/

/-- Entry `k` of node `c`: the pad at `⟨c, k⟩`, 0 off the positions. -/
def tau (ω : Omega (Rest D)) (c k : ℕ) : BitVec 256 :=
  if h : c < 824 ∧ k < capAt c then padVal D ω ⟨⟨c, h.1⟩, ⟨k, h.2⟩⟩ else 0

theorem tau_pos (ω : Omega (Rest D)) (x : Pos) : tau D ω x.1.val x.2.val = padVal D ω x := by
  unfold tau
  rw [dif_pos ⟨x.1.isLt, x.2.isLt⟩]

/-- The low bits of the tape at a low position are the experiment's coordinate. -/
theorem tau_low (ω : Omega (Rest D)) (y : PosLow) :
    (tau D ω (2 + y.1.val) y.2.val).toNat % 2 ^ 120 =
      (coordExp (ω.1, ω.2.1) (labPos.symm y)).val := by
  rw [show tau D ω (2 + y.1.val) y.2.val = padVal D ω (posSplit.symm (.inr y)) from
    tau_pos D ω (posSplit.symm (.inr y)), padVal_low]
  unfold lowOf
  rw [Equiv.apply_symm_apply]
  rfl

/-! ### The draws read the tape -/

/-- The heap node reached from `j` by `path`. -/
def heapFold (j : ℕ) (path : List Bool) : ℕ := path.foldl (fun n b => 2 * n + b.toNat) j

theorem heapFold_heapPath : ∀ j, 1 ≤ j → heapFold 1 (heapPath j) = j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    rw [heapPath]
    split
    · show 1 = j; omega
    · rename_i h
      have e : heapFold 1 (heapPath (j / 2) ++ [decide (j % 2 = 1)]) =
          2 * heapFold 1 (heapPath (j / 2)) + (decide (j % 2 = 1)).toNat := by
        simp [heapFold, List.foldl_append]
      rw [e, ih (j / 2) (by omega) (by omega)]
      rcases Nat.mod_two_eq_zero_or_one j with e | e <;> simp [e] <;> omega

theorem lab_here {m C T : ℕ} {a b : Shape} (j : ℕ) (x : Fin (C + C)) :
    lab (.join m C T a b) j (show Sub (.join m C T a b) from .inl (finSumFinEquiv.symm x)) =
      if x.val < C then (2 * j, x.val) else (2 * j + 1, x.val - C) := by
  rcases h : finSumFinEquiv.symm x with k | k
  · have hx : x = finSumFinEquiv (.inl k) := by rw [← h, Equiv.apply_symm_apply]
    subst hx
    simp [lab]
  · have hx : x = finSumFinEquiv (.inr k) := by rw [← h, Equiv.apply_symm_apply]
    subst hx
    simp [lab]

theorem lab_subAt : ∀ (p : Shape) (j : ℕ) (path : List Bool)
    (x : Fin (Shape.childLen (Shape.follow p path) + Shape.childLen (Shape.follow p path))),
    lab p j (subAt p path x) =
      if x.val < Shape.childLen (Shape.follow p path) then (2 * heapFold j path, x.val)
      else (2 * heapFold j path + 1, x.val - Shape.childLen (Shape.follow p path))
  | .leaf n, _, path, x => False.elim (by
      have h0 := childLen_follow_leaf n path
      have := x.isLt
      omega)
  | .join m C T a b, j, [], x => lab_here j x
  | .join m C T a b, j, false :: r, x => lab_subAt a (2 * j) r x
  | .join m C T a b, j, true :: r, x => lab_subAt b (2 * j + 1) r x

theorem lab_subExp : ∀ (path : List Bool)
    (x : Fin (Shape.childLen (Shape.follow tree path) + Shape.childLen (Shape.follow tree path))),
    lab tree 1 (subExp path x) =
      if x.val < Shape.childLen (Shape.follow tree path) then (2 * heapFold 1 path, x.val)
      else (2 * heapFold 1 path + 1, x.val - Shape.childLen (Shape.follow tree path))
  | [], x => lab_here 1 x
  | false :: r, x => lab_subAt westShape 2 r x
  | true :: r, x => lab_subAt eastShape 3 r x

/-- Value `a` of site `i` (join `j = i + 1`) is entry `a` of node `2j`, or `a - C` of `2j + 1`. -/
theorem siteLab (i : Site) (a : Fin ((spec i).child + (spec i).child)) :
    lab tree 1 (siteSub i a) =
      if a.val < (spec i).child then (2 * (i.val + 1), a.val)
      else (2 * (i.val + 1) + 1, a.val - (spec i).child) := by
  by_cases h : i.val = 0
  · have hc : (spec i).child = size := by
      have : i = 0 := Fin.ext h
      subst this; rfl
    rw [siteSub, dif_pos h]
    dsimp only
    rw [lab_subExp]
    simp only [finCongr_apply, Fin.coe_cast]
    rw [show Shape.childLen (Shape.follow tree []) = (spec i).child from hc.symm]
    simp only [heapFold, List.foldl_nil, h, Nat.zero_add]
  · rw [siteSub, dif_neg h, lab_subExp]
    simp only [finCongr_apply, Fin.coe_cast]
    rw [heapFold_heapPath _ (by omega), childLen_heap i]

/-- The draw of site `i` reads the low 120 bits of the tape at the labels of its values. -/
theorem tau_draw (i : Site) (ω : Omega (Rest D)) (a : Fin ((spec i).child + (spec i).child)) :
    (((draws (Rest D) i).split ω).2 (Fin.cast (draws_addresses (Rest D) i).symm a)).val =
      (tau D ω (lab tree 1 (siteSub i a)).1 (lab tree 1 (siteSub i a)).2).toNat % 2 ^ 120 := by
  rw [draws_value]
  have h1 := labOut_fst (siteSub i a)
  have h2 := labOut_snd (siteSub i a)
  rw [← h1, ← h2, show labOut (siteSub i a) = labPos (siteSub i a) from rfl, tau_low,
    Equiv.symm_apply_apply]

/-- Left values of site `i` are the low bits of node `2j`. -/
theorem tau_draw_left (i : Site) (ω : Omega (Rest D)) (k : Fin (spec i).child) :
    (((draws (Rest D) i).split ω).2 (Fin.cast (draws_addresses (Rest D) i).symm (Fin.castAdd _ k))).val =
      (tau D ω (2 * (i.val + 1)) k.val).toNat % 2 ^ 120 := by
  rw [tau_draw, siteLab]
  simp

/-- Right values of site `i` are the low bits of node `2j + 1`. -/
theorem tau_draw_right (i : Site) (ω : Omega (Rest D)) (k : Fin (spec i).child) :
    (((draws (Rest D) i).split ω).2 (Fin.cast (draws_addresses (Rest D) i).symm (Fin.natAdd _ k))).val =
      (tau D ω (2 * (i.val + 1) + 1) k.val).toNat % 2 ^ 120 := by
  rw [tau_draw, siteLab]
  simp

end
end Uniform2752.Top.Allowance
