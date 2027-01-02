import TopAllowanceTree
import KeygenSearchCharge

/-!
# The draw space of the keygen allowance: Ω, sample, the 411 site draws

Statement and proofs; built by the lead before landing.

New module (step 1 of docs/reduction/KeygenUsual.md). Everything is a fixed regrouping of
coordinates; nothing is adaptive.

* `Omega R := experiment.Ω × Hi × R`: the experiment's tapes, the top 101 bits `Hi` of the root
  child values (the experiment keeps only their 19-bit labels), and any further randomness `R`
  (for the swap coupling of step 2).
* `sampleEquiv R : Omega R ≃ (Hi × R) × experiment.Ω`, the `sample` of `Local.allowance_budget`.
* `draws R : ∀ i : Site, Draw (Omega R) i`. The coordinates of site `i` (heap join `j = i + 1`)
  are the `2 * (spec i).child` raw 120-bit child values of `j`, left child first
  (`N = 2^120`, `k = addresses`, `loc` the identity, `left` the first `(spec i).child`
  positions, `right` the rest); the prefix is everything else. At a join `j ≥ 2` these are the raw
  tape the experiment stores at `j` (`Cut`, found along `heapPath j`). At the root they are the
  root labels joined with `Hi` by low bits: value `label + 2^19 * hi` (`rootValues`,
  `rootValues_mod`, `rootSplit_mod`). `childLen_heap` checks that the join reached by
  `heapPath (i + 1)` in `tree` has child length `(spec i).child` for every site.
* `good R ω := ¬ Exceptional (draws R) ω`, so `rare_of_not_good` holds by definition.
-/

namespace Uniform2752.Top.Allowance
open Trees TreeCost RootRead Finset ShrincsGolfCandidate.Match
set_option autoImplicit false
noncomputable section

/-! ### Regrouping a sample at one join -/

/-- `Ω` regrouped as a prefix and the `C + C` raw 120-bit values of one join. -/
structure Cut (Ω : Type) (C : ℕ) where
  P : Type
  fin : Fintype P
  ne : Nonempty P
  e : Ω ≃ P × (Fin (C + C) → Fin (2 ^ 120))

/-- The subtree reached by a path of turns (`false` left, `true` right). -/
def Shape.follow : Shape → List Bool → Shape
  | p, [] => p
  | .leaf n, _ :: _ => .leaf n
  | .join _ _ _ a _, false :: r => Shape.follow a r
  | .join _ _ _ _ b, true :: r => Shape.follow b r

/-- The child list length of a join (0 at a leaf). -/
def Shape.childLen : Shape → ℕ
  | .leaf _ => 0
  | .join _ n _ _ _ => n

/-- The turns from the heap root `1` to heap node `j`. -/
def heapPath (j : ℕ) : List Bool :=
  if h : j ≤ 1 then [] else heapPath (j / 2) ++ [decide (j % 2 = 1)]
termination_by j
decreasing_by omega

theorem sample_join_Ω {m C T : ℕ} {p q : Shape} (hm : 0 < m) :
    (sample (.join m C T p q)).Ω = ((Fin (C + C) → Fin (2 ^ 120)) × (sample p).Ω × (sample q).Ω) := by
  rw [sample, dif_pos hm]
  rfl

theorem valid_join {m C T : ℕ} {p q : Shape} (h : (Shape.join m C T p q).valid = true) :
    0 < m ∧ p.valid = true ∧ q.valid = true := by
  simp only [Shape.valid, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1.1, h.1.2, h.2⟩

theorem sample_nonempty : ∀ p : Shape, p.valid = true → Nonempty (sample p).Ω
  | .leaf n, _ => by rw [sample]; exact ⟨()⟩
  | .join m C T p q, h => by
    obtain ⟨hm, hp, hq⟩ := valid_join h
    rw [sample_join_Ω hm]
    exact ⟨(fun _ => ⟨0, by positivity⟩, (sample_nonempty p hp).some,
      (sample_nonempty q hq).some)⟩

instance fintypeSample (p : Shape) : Fintype (sample p).Ω := (sample p).finite

/-- `A × (P × X) × B ≃ (A × P × B) × X`. -/
def leftRegroup (A P X B : Type) : A × (P × X) × B ≃ (A × P × B) × X where
  toFun x := ((x.1, x.2.1.1, x.2.2), x.2.1.2)
  invFun y := (y.1.1, (y.1.2.1, y.2), y.1.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- `A × B × (P × X) ≃ (A × B × P) × X`. -/
def rightRegroup (A B P X : Type) : A × B × (P × X) ≃ (A × B × P) × X where
  toFun x := ((x.1, x.2.1, x.2.2.1), x.2.2.2)
  invFun y := (y.1.1, y.1.2.1, (y.1.2.2, y.2))
  left_inv _ := rfl
  right_inv _ := rfl

instance (n : ℕ) : Nonempty (Fin (2 ^ n)) := ⟨⟨0, by positivity⟩⟩

/-- The regrouping of `sample p` at the node reached by `path`. -/
def cut : (p : Shape) → p.valid = true → (path : List Bool) →
    Cut (sample p).Ω (Shape.childLen (Shape.follow p path))
  | .leaf n, hv, path => by
    have h0 : Shape.childLen (Shape.follow (.leaf n) path) = 0 := by cases path <;> rfl
    rw [h0]
    haveI : IsEmpty (Fin (0 + 0)) := ⟨fun i => absurd i.2 (by simp)⟩
    exact { P := (sample (.leaf n)).Ω, fin := inferInstance,
            ne := sample_nonempty _ hv, e := (Equiv.prodUnique _ _).symm }
  | .join m C T p q, h, [] =>
    { P := (sample p).Ω × (sample q).Ω
      fin := inferInstance
      ne := ⟨((sample_nonempty p (valid_join h).2.1).some,
        (sample_nonempty q (valid_join h).2.2).some)⟩
      e := (Equiv.cast (sample_join_Ω (valid_join h).1)).trans (Equiv.prodComm _ _) }
  | .join m C T p q, h, false :: r =>
    let c := cut p (valid_join h).2.1 r
    let _ := c.fin
    have := c.ne
    have := sample_nonempty q (valid_join h).2.2
    { P := (Fin (C + C) → Fin (2 ^ 120)) × c.P × (sample q).Ω
      fin := inferInstance
      ne := inferInstance
      e := (Equiv.cast (sample_join_Ω (valid_join h).1)).trans
        (((Equiv.refl _).prodCongr (c.e.prodCongr (Equiv.refl _))).trans
          (leftRegroup _ _ _ _)) }
  | .join m C T p q, h, true :: r =>
    let c := cut q (valid_join h).2.2 r
    let _ := c.fin
    have := c.ne
    have := sample_nonempty p (valid_join h).2.1
    { P := (Fin (C + C) → Fin (2 ^ 120)) × (sample p).Ω × c.P
      fin := inferInstance
      ne := inferInstance
      e := (Equiv.cast (sample_join_Ω (valid_join h).1)).trans
        (((Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr c.e)).trans
          (rightRegroup _ _ _ _)) }

/-- At the path's end the coordinates are the join's own raw tape. -/
theorem cut_nil_coords {m C T : ℕ} {p q : Shape} (h : (Shape.join m C T p q).valid = true)
    (ω : (sample (.join m C T p q)).Ω) :
    ((cut (.join m C T p q) h []).e ω).2 = (cast (sample_join_Ω (valid_join h).1) ω).1 := rfl

/-! ### The experiment -/

theorem tree_valid : tree.valid = true := schedule.2.1

theorem west_valid : westShape.valid = true := (valid_join tree_valid).2.1
theorem east_valid : eastShape.valid = true := (valid_join tree_valid).2.2

theorem experiment_Ω : experiment.Ω = (Lists × (sample westShape).Ω × (sample eastShape).Ω) := rfl

instance : Fintype experiment.Ω := experiment.finite

/-- The regrouping of the experiment at a join below the root, by its path. -/
def expCut : (path : List Bool) → path ≠ [] →
    Cut experiment.Ω (Shape.childLen (Shape.follow tree path))
  | false :: r, _ =>
    let c := cut westShape west_valid r
    let _ := c.fin
    have := c.ne
    have := sample_nonempty eastShape east_valid
    { P := Lists × c.P × (sample eastShape).Ω
      fin := inferInstance
      ne := ⟨(fun _ => ⟨0, by decide⟩, fun _ => ⟨0, by decide⟩), Classical.arbitrary _,
        Classical.arbitrary _⟩
      e := ((Equiv.refl _).prodCongr (c.e.prodCongr (Equiv.refl _))).trans
        (leftRegroup _ _ _ _) }
  | true :: r, _ =>
    let c := cut eastShape east_valid r
    let _ := c.fin
    have := c.ne
    have := sample_nonempty westShape west_valid
    { P := Lists × (sample westShape).Ω × c.P
      fin := inferInstance
      ne := ⟨(fun _ => ⟨0, by decide⟩, fun _ => ⟨0, by decide⟩), Classical.arbitrary _,
        Classical.arbitrary _⟩
      e := ((Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr c.e)).trans
        (rightRegroup _ _ _ _) }
  | [], h => absurd rfl h

set_option maxRecDepth 16000 in
/-- The join at heap node `i + 1` of `tree` has child length `(spec i).child`. -/
theorem childLen_heap : ∀ i : Site,
    Shape.childLen (Shape.follow tree (heapPath (i.val + 1))) = (spec i).child := by
  decide +kernel

theorem heapPath_ne {j : ℕ} (h : 2 ≤ j) : heapPath j ≠ [] := by
  rw [heapPath, dif_neg (by omega)]
  simp

/-! ### Ω, sample and the draws -/

/-- The top 101 bits of the root child values. -/
abbrev Hi := Fin (size + size) → Fin (2 ^ 101)

/-- The draw space: experiment tapes, root high bits, and further randomness `R`. -/
abbrev Omega (R : Type) := experiment.Ω × Hi × R

/-- `sample` of `Local.allowance_budget`: the experiment's coordinates and the rest. -/
def sampleEquiv (R : Type) : Omega R ≃ (Hi × R) × experiment.Ω := Equiv.prodComm _ _

/-- A label (low 19 bits) and high bits as one 120-bit value: `label + 2^19 * hi`. -/
def joinBits : Fin modulus × Fin (2 ^ 101) ≃ Fin (2 ^ 120) :=
  (Equiv.prodComm _ _).trans (finProdFinEquiv.trans (finCongr (by norm_num [modulus])))

theorem joinBits_val (a : Fin modulus) (b : Fin (2 ^ 101)) :
    (joinBits (a, b)).val = a.val + 2 ^ 19 * b.val := by
  simp only [joinBits, Equiv.trans_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, finCongr_apply,
    Fin.val_cast, finProdFinEquiv_apply_val]
  norm_num [modulus]

/-- The root lists, left first, as one list of `size + size` labels. -/
def flatLists : Lists ≃ (Fin (size + size) → Fin modulus) :=
  (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans (finSumFinEquiv.arrowCongr (Equiv.refl _))

/-- The root child values from their labels and high bits. -/
def rootValues : Lists × Hi ≃ (Fin (size + size) → Fin (2 ^ 120)) :=
  (flatLists.prodCongr (Equiv.refl _)).trans
    ((Equiv.arrowProdEquivProdArrow _ _ _).symm.trans ((Equiv.refl _).arrowCongr joinBits))

/-- The low 19 bits of a root value are its label. -/
theorem rootValues_mod (l : Lists) (hi : Hi) (a : Fin (size + size)) :
    (rootValues (l, hi) a).val % 2 ^ 19 = (flatLists l a).val := by
  have hl : (flatLists l a).val < 2 ^ 19 := (flatLists l a).isLt
  have e : rootValues (l, hi) a = joinBits (flatLists l a, hi a) := rfl
  rw [e, joinBits_val]
  omega

/-- A site draw from a regrouping of its `2 * child` values. -/
def mkDraw {Ω : Type} (i : Site) (P : Type) [Fintype P] [Nonempty P]
    (e : Ω ≃ P × (Fin ((spec i).child + (spec i).child) → Fin (2 ^ 120))) : Draw Ω i where
  N := 2 ^ 120
  wide := by norm_num
  addresses := (spec i).child + (spec i).child
  k := (spec i).child + (spec i).child
  maximum := by omega
  Prefix := P
  finite := inferInstance
  inhabited := inferInstance
  split := e
  loc _ := Function.Embedding.refl _
  left _ := univ.filter fun a => a.val < (spec i).child
  right _ := univ.filter fun a => (spec i).child ≤ a.val

/-- Regroup `Omega R` around a regrouping of the experiment. -/
def outer (R : Type) {C : ℕ} (c : Cut experiment.Ω C) :
    Omega R ≃ (c.P × Hi × R) × (Fin (C + C) → Fin (2 ^ 120)) :=
  (c.e.prodCongr (Equiv.refl _)).trans
    { toFun := fun x => ((x.1.1, x.2), x.1.2)
      invFun := fun y => ((y.1.1, y.2), y.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The root regrouping: prefix the two subtrees and `R`; values `rootValues`. -/
def rootSwap (R : Type) :
    Omega R ≃ (((sample westShape).Ω × (sample eastShape).Ω) × R) × (Lists × Hi) where
  toFun x := ((x.1.2, x.2.2), (x.1.1, x.2.1))
  invFun y := ((y.2.1, y.1.1), (y.2.2, y.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

def rootSplit (R : Type) :
    Omega R ≃ (((sample westShape).Ω × (sample eastShape).Ω) × R) ×
      (Fin (size + size) → Fin (2 ^ 120)) :=
  (rootSwap R).trans ((Equiv.refl _).prodCongr rootValues)

/-- The root values' low 19 bits are the experiment's root labels, left list first. -/
theorem rootSplit_mod (R : Type) (ω : Omega R) (a : Fin (size + size)) :
    (((rootSplit R) ω).2 a).val % 2 ^ 19 = (flatLists ω.1.1 a).val :=
  rootValues_mod ω.1.1 ω.2.1 a

/-- Transport a values type along an equal child length. -/
def valuesCongr {Ω P : Type} {C C' : ℕ} (h : C = C')
    (e : Ω ≃ P × (Fin (C + C) → Fin (2 ^ 120))) : Ω ≃ P × (Fin (C' + C') → Fin (2 ^ 120)) :=
  e.trans ((Equiv.refl _).prodCongr ((finCongr (by rw [h])).arrowCongr (Equiv.refl _)))

variable (R : Type) [Fintype R] [Nonempty R]

/-- The 411 site draws. -/
def draws : ∀ i : Site, Draw (Omega R) i := fun i =>
  if h : i.val = 0 then
    have hc : size = (spec i).child := by
      have : i = 0 := Fin.ext h
      subst this; rfl
    have := sample_nonempty westShape west_valid
    have := sample_nonempty eastShape east_valid
    mkDraw i _ (valuesCongr hc (rootSplit R))
  else
    let c := expCut (heapPath (i.val + 1)) (heapPath_ne (by omega))
    let _ := c.fin
    have := c.ne
    mkDraw i _ (valuesCongr (childLen_heap i) (outer R c))

/-- Good draws: no site is short or tied. -/
def good (ω : Omega R) : Prop := ¬ Exceptional (draws R) ω

theorem rare_of_not_good (ω : Omega R) (h : ¬ good R ω) : Exceptional (draws R) ω :=
  not_not.mp h

instance : Fintype (Omega R) := inferInstance

theorem draws_N (i : Site) : (draws R i).N = 2 ^ 120 := by
  unfold draws; split <;> rfl

theorem draws_addresses (i : Site) :
    (draws R i).addresses = (spec i).child + (spec i).child := by
  unfold draws; split <;> rfl

end
end Uniform2752.Top.Allowance
