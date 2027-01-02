import Uniform2752Profile
import FreshRetryRows
/-!
# The 2,752 failure mask and its key law (FailureScope §§2–5)

docs/reduction/Uniform2754WorkerThreeFailureScope.md replaces the 2,754 test `fixedFailures` by a
mask g built from the 2,752 signer. This module builds g for any block layout and any zero-witness
predicates, proves §3's `keep` and §5's assembly, and leaves §4 open as named inputs.

* `RowLayout`, `Layout`: per address of a row (top `Fin 412`, suffix `Tail`, branch `Branch`, leaf
  `P`), its block `J a ↪ D` and its fixed set `F a`. `F a` is required to contain its own block,
  every higher row's blocks and a common set `fixed` (chain, HT3, installed data).
* `field F W x`: the addresses `a` with a table `y` that equals `x` on `F a` and satisfies the
  witness `W a y`. These are §2's upper rows ("some successful sign has a completed zero at that
  call, allowing every extension" off `F a`).
* `mask L W (sk, x)`: top, suffix and branch are `field`s. The leaf is the addresses clear of the
  three upper sets (U of §2) with a leaf witness (§2's sₚ = 0) on an extension off `F p`.
* `field_keep`, `leaf_keep`: §3's `keep`, in both directions. Replacing the block of `a` does not
  change membership of `b ≠ a`.
* `installed`: §5's `Installed` with Ω = J → Ans and ι empty. `Search.failed (v, _)` is
  "a ∈ field after installing v", so `fail` is immediate.
* `Local`, `Local.bound`: a `FreshRetry.Row` on J → Ans at judge layer ℓ, the implication
  B → short ∨ stops (`covers`) and `pr short ≤ loss ℓ` give (1), `pr B ≤ share ℓ`, by `Row.le`.
* `profile`, `law_mask`: `Profile.forest` and joint_leaf, joint_branch, joint_suffix and joint_top at
  keys = original D and lower = pure give `Laws (original D) (mask L W)`.

NAMED INPUTS:
* `Layout`: the blocks and the disjointness (`apart` in a row; owner blocks outside every upper
  `F`; each lower block outside every higher `F`, `low_*`). This is the header and packet-field argument of §3.
* `Witness`: the zero-witness predicates (UpperLaw §4.1's W* on the upper rows, built in
  `Uniform2752MaskUpperWitness`; the owner's physical bit).
* `Bounds`: one `Local` per row, sk, address and old table: §4's FreshRetry row, the new `fail`
  field B → short ∨ stops, and `pr short ≤ loss ℓ`. The note leaves all three open.
-/
namespace Uniform2752.Reuse.Mask
open Alias29.Shortage Alias29.Shortage.Keys
open ShrincsGolf ShrincsGolfCandidate.CodeW Finset
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail
open Short2755.Primary.RootGame.FitsCert
open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Match (pr pr_mono pr_equiv)
open Uniform2752.CarryPath (share)
open Uniform2753.CountScreen.Rates (loss)
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 850000

variable {D : Finset Query}

/-- NAMED INPUT (part of `Layout`). One row: the block and fixed set of each address. -/
structure RowLayout (D : Finset Query) (A : Type) where
  J : A → Type
  [jf : ∀ a, Fintype (J a)]
  [jd : ∀ a, DecidableEq (J a)]
  block : ∀ a, J a ↪ D
  F : A → Set D
  own : ∀ a j, block a j ∈ F a
  apart : ∀ a b, b ≠ a → ∀ j, block a j ∉ F b

attribute [instance] RowLayout.jf RowLayout.jd

/-- The block of `a` as a placement: inclusion in D, independent of the table. -/
def RowLayout.place {A : Type} (L : RowLayout D A) (a : A) : Placement D (L.J a) :=
  ⟨fun _ => L.block a, fun _ _ _ => rfl⟩

theorem install_off {A : Type} (L : RowLayout D A) (a : A) (x : D → Ans) (v : L.J a → Ans) (d : D)
    (hd : ∀ j, L.block a j ≠ d) : (L.place a).install x v d = x d := by
  unfold Placement.install
  rw [dif_neg]
  rintro ⟨j, hj⟩
  exact hd j hj

/-- An address is in the field iff some table agreeing with `x` on `F a` has a witness at `a`. -/
def field {A : Type} [Fintype A] (F : A → Set D) (W : A → (D → Ans) → Prop) (x : D → Ans) :
    Finset A :=
  Finset.univ.filter fun a => ∃ y : D → Ans, (∀ d ∈ F a, y d = x d) ∧ W a y

theorem field_congr {A : Type} [Fintype A] {F : A → Set D} {W : A → (D → Ans) → Prop}
    {x x' : D → Ans} {a : A} (h : ∀ d ∈ F a, x d = x' d) : a ∈ field F W x ↔ a ∈ field F W x' := by
  simp only [field, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨y, hy, w⟩; exact ⟨y, fun d hd => (hy d hd).trans (h d hd), w⟩
  · rintro ⟨y, hy, w⟩; exact ⟨y, fun d hd => (hy d hd).trans (h d hd).symm, w⟩

/-- §3: replacing the block of `a` does not change the membership of `b ≠ a`. -/
theorem field_keep {A : Type} [Fintype A] (L : RowLayout D A) (W : A → (D → Ans) → Prop)
    (x : D → Ans) {a b : A} (v : L.J a → Ans) (hb : b ≠ a) :
    b ∈ field L.F W ((L.place a).install x v) ↔ b ∈ field L.F W x :=
  field_congr fun d hd => install_off L a x v d fun j e => L.apart a b hb j (e ▸ hd)

/-- NAMED INPUT. The four rows, with the owner blocks outside every upper fixed set. -/
structure Layout (D : Finset Query) where
  top : RowLayout D (Fin 412)
  suffix : RowLayout D Tail
  branch : RowLayout D Branch
  leaf : RowLayout D P
  owner_top : ∀ p j t, leaf.block p j ∉ top.F t
  owner_suffix : ∀ p j s, leaf.block p j ∉ suffix.F s
  owner_branch : ∀ p j b, leaf.block p j ∉ branch.F b
  /-- Lower blocks lie outside every higher fixed set. -/
  low_top_suffix : ∀ s j t, suffix.block s j ∉ top.F t
  low_top_branch : ∀ b j t, branch.block b j ∉ top.F t
  low_suffix_branch : ∀ b j s, branch.block b j ∉ suffix.F s
  /-- The data held fixed in every test (chain, HT3, installed coefficients). -/
  fixed : Set D
  fixed_top : ∀ t, fixed ⊆ top.F t
  fixed_suffix : ∀ s, fixed ⊆ suffix.F s
  fixed_branch : ∀ b, fixed ⊆ branch.F b
  fixed_leaf : ∀ p, fixed ⊆ leaf.F p
  /-- Every higher block is held fixed (§2). -/
  up_suffix : ∀ s t j, top.block t j ∈ suffix.F s
  up_branch_top : ∀ b t j, top.block t j ∈ branch.F b
  up_branch : ∀ b s j, suffix.block s j ∈ branch.F b
  up_leaf_top : ∀ p t j, top.block t j ∈ leaf.F p
  up_leaf_suffix : ∀ p s j, suffix.block s j ∈ leaf.F p
  up_leaf : ∀ p b j, branch.block b j ∈ leaf.F p

/-- NAMED INPUT. The zero witnesses, any predicates. The intended ones are UpperLaw §4.1's W*
(`Uniform2752MaskUpperWitness.wstar`): for top, suffix and branch, "the tree is enabled and some
completed zero of that tree in a successful sign has the same endpoint data e and the entire block
J(i) equal to the current block" (a fixed range of zeros; constant on F(i), eq. (3), so the
existential in `field` collapses to it); for an owner, "the isolated zero-base routine at tₚ on the
normalized block has no finite first exit with return one" (the physical bit, nontermination
included). -/
structure Witness (D : Finset Query) where
  top : Fin 412 → (D → Ans) → Prop
  suffix : Tail → (D → Ans) → Prop
  branch : Branch → (D → Ans) → Prop
  leaf : P → (D → Ans) → Prop

/-- The leaf addresses clear of the three upper sets (U of §2). -/
def clear (L : Layout D) (W : Witness D) (x : D → Ans) (p : P) : Prop :=
  p.2 ∉ field L.branch.F W.branch x ∧ p.2.2 ∉ field L.suffix.F W.suffix x ∧
    p.2.2.2 ∉ field L.top.F W.top x

def leafField (L : Layout D) (W : Witness D) (x : D → Ans) : Finset P :=
  Finset.univ.filter fun p => clear L W x p ∧
    ∃ y : D → Ans, (∀ d ∈ L.leaf.F p, y d = x d) ∧ W.leaf p y

/-- The 2,752 failure mask of §2. -/
def mask (L : SecretKey → Layout D) (W : SecretKey → Witness D) (z : Seed D) : Failures :=
  ⟨leafField (L z.1) (W z.1) z.2, field (L z.1).branch.F (W z.1).branch z.2,
    field (L z.1).suffix.F (W z.1).suffix z.2, field (L z.1).top.F (W z.1).top z.2⟩

/-- §3 at the leaf: an owner block replacement keeps U and every other leaf address. -/
theorem leaf_keep (L : Layout D) (W : Witness D) (x : D → Ans) {a b : P}
    (v : L.leaf.J a → Ans) (hb : b ≠ a) :
    b ∈ leafField L W ((L.leaf.place a).install x v) ↔ b ∈ leafField L W x := by
  have off : ∀ (S : Set D), (∀ j, L.leaf.block a j ∉ S) →
      ∀ d ∈ S, (L.leaf.place a).install x v d = x d :=
    fun S h d hd => install_off L.leaf a x v d fun j e => h j (e ▸ hd)
  have ub : ∀ c, c ∈ field L.branch.F W.branch ((L.leaf.place a).install x v) ↔
      c ∈ field L.branch.F W.branch x :=
    fun c => field_congr (off _ fun j => L.owner_branch a j c)
  have us : ∀ c, c ∈ field L.suffix.F W.suffix ((L.leaf.place a).install x v) ↔
      c ∈ field L.suffix.F W.suffix x :=
    fun c => field_congr (off _ fun j => L.owner_suffix a j c)
  have ut : ∀ c, c ∈ field L.top.F W.top ((L.leaf.place a).install x v) ↔
      c ∈ field L.top.F W.top x :=
    fun c => field_congr (off _ fun j => L.owner_top a j c)
  have own := off _ fun j => L.leaf.apart a b hb j
  have cl : clear L W ((L.leaf.place a).install x v) b ↔ clear L W x b := by
    unfold clear; rw [ub, us, ut]
  unfold leafField
  rw [Finset.mem_filter, Finset.mem_filter]
  refine and_congr Iff.rfl (and_congr cl ?_)
  constructor
  · rintro ⟨y, hy, w⟩; exact ⟨y, fun d hd => (hy d hd).trans (own d hd), w⟩
  · rintro ⟨y, hy, w⟩; exact ⟨y, fun d hd => (hy d hd).trans (own d hd).symm, w⟩

/-- NAMED INPUT, per row, sk, address and old table (§4): a `FreshRetry.Row` on J → Ans at judge
layer ℓ, the new `fail` field `covers` (B → short ∨ stops), and `pr short ≤ loss ℓ`. -/
structure Local (ℓ : ℕ) (J : Type) [Fintype J] [DecidableEq J] (B : (J → Ans) → Prop) where
  row : FreshRetry.Row (J → Ans) ℓ
  covers : ∀ v, B v → row.fails v
  short : pr row.short ≤ (loss ℓ : ℝ)

/-- (1) of §4 from the three inputs, by `Row.le`. -/
theorem Local.bound {ℓ : ℕ} {J : Type} [Fintype J] [DecidableEq J] {B : (J → Ans) → Prop}
    (h : Local ℓ J B) (hℓ : ℓ < 4) : pr B ≤ (share ℓ : ℝ) :=
  (pr_mono h.covers).trans (h.row.le hℓ h.short)

/-- §5: the `Installed` row of address `a` with Ω = J → Ans and ι empty. -/
def installed {A : Type} [Fintype A] (L : RowLayout D A) (bad : (D → Ans) → Finset A) (a : A)
    {Pa : ℚ} (keep : ∀ x v b, b ≠ a → b ∈ bad ((L.place a).install x v) → b ∈ bad x)
    (bound : ∀ x, pr (fun v : L.J a → Ans => a ∈ bad ((L.place a).install x v)) ≤ (Pa : ℝ)) :
    Installed bad Pa a where
  J := L.J a
  Ω := L.J a → Ans
  ι := Empty
  p := L.place a
  parse := (Equiv.prodUnique (L.J a → Ans) (Empty → Ans)).symm
  data x := ⟨fun z => a ∈ bad ((L.place a).install x z.1),
    (pr_equiv (Equiv.prodUnique (L.J a → Ans) (Empty → Ans))
      (fun v => a ∈ bad ((L.place a).install x v))).le.trans (bound x)⟩
  keep := keep
  fail _ _ h := h

/-- NAMED INPUT. One `Local` for every row, sk, address and old table. -/
structure Bounds (L : SecretKey → Layout D) (W : SecretKey → Witness D) where
  leaf : ∀ sk p x, Local 0 ((L sk).leaf.J p)
    (fun v => p ∈ leafField (L sk) (W sk) (((L sk).leaf.place p).install x v))
  branch : ∀ sk b x, Local 1 ((L sk).branch.J b)
    (fun v => b ∈ field (L sk).branch.F (W sk).branch (((L sk).branch.place b).install x v))
  suffix : ∀ sk s x, Local 2 ((L sk).suffix.J s)
    (fun v => s ∈ field (L sk).suffix.F (W sk).suffix (((L sk).suffix.place s).install x v))
  top : ∀ sk t x, Local 3 ((L sk).top.J t)
    (fun v => t ∈ field (L sk).top.F (W sk).top (((L sk).top.place t).install x v))

def shares : Fin 4 → ℚ := fun ℓ => share ℓ.val

def profile (L : SecretKey → Layout D) (W : SecretKey → Witness D) (hb : Bounds L W) :
    Profile (mask L W) shares where
  leaf sk p := installed (L sk).leaf (fun t => (mask L W (sk, t)).leaf) p
    (fun x v b hne h => (leaf_keep (L sk) (W sk) x v hne).mp h)
    (fun x => (hb.leaf sk p x).bound (by decide))
  branch sk b := installed (L sk).branch (fun t => (mask L W (sk, t)).branch) b
    (fun x v c hne h => (field_keep _ _ x v hne).mp h)
    (fun x => (hb.branch sk b x).bound (by decide))
  suffix sk s := installed (L sk).suffix (fun t => (mask L W (sk, t)).suffix) s
    (fun x v c hne h => (field_keep _ _ x v hne).mp h)
    (fun x => (hb.suffix sk s x).bound (by decide))
  top sk t := installed (L sk).top (fun t' => (mask L W (sk, t')).top) t
    (fun x v c hne h => (field_keep _ _ x v hne).mp h)
    (fun x => (hb.top sk t x).bound (by decide))

theorem share_mul (ℓ : Fin 4) : shares ℓ * ((2 ^ Uniform2753.CountScreen.Rates.bits ℓ.val - 1 : ℕ) : ℚ) ≤ 1 := by
  fin_cases ℓ <;>
    simp [shares, share, Uniform2752.CountScreen.data, Uniform2753.CountScreen.Rates.bits] <;> norm_num

/-- §5: the seven moment bounds at keys = original D for the 2,752 mask. -/
theorem law_mask (L : SecretKey → Layout D) (W : SecretKey → Witness D) (hb : Bounds L W) :
    Laws (original D) (mask L W) := by
  have prior : 𝒮[original D >>= fun k => (pure k : ProbComp (Seed D))] = 𝒮[original D] := by simp
  have eq : ∀ k, ∀ t ∈ support (pure k : ProbComp (Seed D)), mask L W k = mask L W t := by
    intro k t ht
    have e : t = k := by simpa using ht
    rw [e]
  have w := (profile L W hb).forest
  exact ⟨joint_leaf prior eq w (by decide) (share_mul 0) 110,
    joint_branch prior eq w (by decide) (share_mul 1) 58,
    joint_suffix prior eq w (by decide) (share_mul 2) 3,
    joint_top prior eq w (by decide) (share_mul 3) 1,
    joint_branch prior eq w (by decide) (share_mul 1) 121,
    joint_suffix prior eq w (by decide) (share_mul 2) 13,
    joint_top prior eq w (by decide) (share_mul 3) 6⟩

end
end Uniform2752.Reuse.Mask
