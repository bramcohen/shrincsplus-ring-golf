import Uniform2752MaskUpperWitness
import Uniform2752MaskClasses
/-!
# The owner zero witness and the owner fixed set F(p) = F₀(p) ∪ Dₚ (UpperLaw §§4.1–4.2, patched)

* `Classes.layoutWith X hX`: `Classes.layout` with the leaf fixed sets enlarged,
  `F(p) = F₀(p) ∪ X p`, for any sets `X p` of cells in no block (`hX`). Every Layout field is
  proved; `apart` holds because a block cell has `row = some (.leaf a)` and an `X` cell has
  `row = none`. The upper rows keep `F = F₀`.
* `deepPlace q`: for an unframed one-block query with low byte 231 and ring row
  `w1 / 2^26 % 64` in 2..45, the place `w0 / 256`. `deepAt p`: the deep packets whose place
  decodes (`posAddr`) to the owner `p` (Dₚ; DeepRead §2.1).
* `deep_row_none`: a deep packet is in no 2,752 block (it classifies as `.other`, and is no judge
  draw), so `layoutDeep D := classes2752.layoutWith deepAt _` is a Layout, with
  `deep_mem : q ∈ Dₚ → q ∈ (layoutDeep D).leaf.F p`.
* `OwnerRow L`: the isolated zero-base routine at an owner: the incoming carry `t p y`, the
  normalized block `nb p y`, and the predicate `exitOne t nb` ("a finite first exit with return
  one"). NAMED INPUT (`t_hi`, `nb_F`): the carry is determined by the higher data
  (`upperHiLeaf`: fixed ∪ top ∪ suffix ∪ branch blocks) and the normalized block by `y` on F(p).
  `OwnerRow.W p y := ¬ exitOne (t p y) (nb p y)` (§4.1: no finite first exit with return one,
  nontermination included).
* `OwnerRow.W_congr` (eq. 3 at an owner), `mem_leafField`: the leaf field of the full W* witness
  is `clear ∧ W`, the existential collapsed.
* `wfull`, `law_wfull`: the Witness with W* on all four rows, and `law_rows` at it.

Cells in neither G nor any block range freely: they are in no `F` (upper or owner) except that
the deep ring rows (low byte 231, rows 2–45) are now in the owner's F(p) via `deepAt`. The rest are
framed queries, queries classified `.other` (other than deep rows), and queries of a block kind
whose decoder returns none (`treeAddr`, `posAddr` or the place reading out of range). These are
intended extension data: independent, unused non-draw entries in every test.

Not claimed: the physical routine itself (`exitOne`, `t`, `nb` are abstract here), that it
satisfies `t_hi` and `nb_F`, or that `deepAt` is all of DeepRead's Dₚ (operands included).
-/
namespace Uniform2752.Reuse.Mask
open Alias29.Shortage Alias29.Shortage.Keys
open ShrincsGolf Finset
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail
open Short2755.Primary.RootGame.FitsCert
open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2795.Wire (unpackWord)
open Short2755.Primary.RootGame.Alias29.External.Projection (frame)
open Alias29.U2752.PacketClassifier (classifyQuery classifyWords PacketKind)
open Alias29.U2752.OfferClass (offerOf offerWords)
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 40000

variable {D : Finset Query}

namespace Classes
variable (C : Classes)

/-- `Classes.layout` with the owner fixed sets enlarged by cells in no block. -/
def layoutWith (D : Finset Query) (X : P → Set Query) (hX : ∀ p q, q ∈ X p → C.row q = none) :
    Layout D where
  top := C.rowLayout Addr.top (fun _ _ h => by cases h; rfl) fun _ _ => rfl
  suffix := C.rowLayout Addr.suffix (fun _ _ h => by cases h; rfl) fun _ _ => rfl
  branch := C.rowLayout Addr.branch (fun _ _ h => by cases h; rfl) fun _ _ => rfl
  leaf :=
    { J := fun p => {q : D // C.row q.1 = some (.leaf p)}
      block := fun _ => Function.Embedding.subtype _
      F := fun p => C.F (.leaf p) ∪ {q | q.1 ∈ X p}
      own := fun _ j => Or.inl (Or.inr (Or.inr j.2))
      apart := fun a b hne j => by
        rintro (h | h)
        · exact (C.rowLayout (D := D) Addr.leaf (fun _ _ h => by cases h; rfl)
            (fun _ _ => rfl)).apart a b hne j h
        · have hj : C.row ((Function.Embedding.subtype _ j : D) : Query) = some (.leaf a) := j.2
          rw [hX b _ h] at hj
          cases hj }
  owner_top p j t := C.not_mem_F_lower (by simp [Addr.rank]) _ j.2
  owner_suffix p j s := C.not_mem_F_lower (by simp [Addr.rank]) _ j.2
  owner_branch p j b := C.not_mem_F_lower (by simp [Addr.rank]) _ j.2
  low_top_suffix s j t := C.not_mem_F_lower (by simp [Addr.rank]) _ j.2
  low_top_branch b j t := C.not_mem_F_lower (by simp [Addr.rank]) _ j.2
  low_suffix_branch b j s := C.not_mem_F_lower (by simp [Addr.rank]) _ j.2
  fixed := {q | q.1 ∈ C.G}
  fixed_top _ _ h := Or.inl h
  fixed_suffix _ _ h := Or.inl h
  fixed_branch _ _ h := Or.inl h
  fixed_leaf _ _ h := Or.inl (Or.inl h)
  up_suffix s t j := C.mem_F_of_higher (by simp [Addr.rank]) _ j.2
  up_branch_top b t j := C.mem_F_of_higher (by simp [Addr.rank]) _ j.2
  up_branch b s j := C.mem_F_of_higher (by simp [Addr.rank]) _ j.2
  up_leaf_top p t j := Or.inl (C.mem_F_of_higher (by simp [Addr.rank]) _ j.2)
  up_leaf_suffix p s j := Or.inl (C.mem_F_of_higher (by simp [Addr.rank]) _ j.2)
  up_leaf p b j := Or.inl (C.mem_F_of_higher (by simp [Addr.rank]) _ j.2)

theorem layoutWith_fixed_G (D : Finset Query) (X : P → Set Query)
    (hX : ∀ p q, q ∈ X p → C.row q = none) : ∀ q : D, q.1 ∈ C.G → q ∈ (C.layoutWith D X hX).fixed :=
  fun _ h => h

end Classes

/-- The place of a deep packet: low byte 231, ring row 2..45. -/
def deepPlace (q : Query) : Option ℕ :=
  if (frame q).isSome then none
  else if q.1 ≠ 0 then none
  else if (unpackWord q.2 0).toNat % 256 = 231 ∧ 2 ≤ (unpackWord q.2 1).toNat / 2 ^ 26 % 64 ∧
      (unpackWord q.2 1).toNat / 2 ^ 26 % 64 ≤ 45 then some ((unpackWord q.2 0).toNat / 256)
  else none

/-- Dₚ: the deep packets at owner `p`. -/
def deepAt (p : P) : Set Query :=
  {q | ∃ n, deepPlace q = some n ∧ Alias29.U2752.MaskClasses.posAddr n = some (.leaf p)}

theorem deep_class {q : Query} {n : ℕ} (h : deepPlace q = some n) :
    classifyQuery q = .other ∧ offerOf q = none := by
  unfold deepPlace at h
  split_ifs at h with h1 h2 h3
  constructor
  · unfold classifyQuery
    rw [if_neg h1, if_neg h2]
    unfold classifyWords
    simp only [h3.1, if_true]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · unfold offerOf offerWords
    rw [if_neg h1, if_neg h2, if_neg (by omega)]

theorem deep_row_none {q : Query} {n : ℕ} (h : deepPlace q = some n) :
    Alias29.U2752.MaskClasses.row2752 q = none := by
  obtain ⟨hc, ho⟩ := deep_class h
  unfold Alias29.U2752.MaskClasses.row2752 Alias29.U2752.MaskClasses.kindRow
  rw [hc]
  have h2 : Alias29.U2752.MaskClasses.offerAddr2752 q = none := by
    simp only [Alias29.U2752.MaskClasses.offerAddr2752, ho, Option.bind_none]
  rw [h2]
  rfl

/-- The concrete 2,752 Layout with F(p) = F₀(p) ∪ Dₚ. -/
theorem deep_classes_none (p : P) (q : Query) (hq : q ∈ deepAt p) :
    Alias29.U2752.MaskClasses.classes2752.row q = none := by
  simp only [deepAt, Set.mem_setOf_eq] at hq
  obtain ⟨n, h, _⟩ := hq
  have e := deep_row_none h
  simp only [Alias29.U2752.MaskClasses.classes2752]
  exact e

def layoutDeep (D : Finset Query) : Layout D :=
  Alias29.U2752.MaskClasses.classes2752.layoutWith D deepAt deep_classes_none

theorem deep_mem (p : P) (q : D) (h : q.1 ∈ deepAt p) : q ∈ (layoutDeep D).leaf.F p :=
  Or.inr h

/-- The data held fixed for the owner carry: fixed ∪ all upper blocks. -/
def upperHiLeaf (L : Layout D) : Set D :=
  L.fixed ∪ L.top.cells ∪ L.suffix.cells ∪ L.branch.cells

theorem upperHiLeaf_le (L : Layout D) (p : P) : upperHiLeaf L ⊆ L.leaf.F p := by
  rintro d (((hd | ⟨t, j, rfl⟩) | ⟨s, j, rfl⟩) | ⟨b, j, rfl⟩)
  · exact L.fixed_leaf p hd
  · exact L.up_leaf_top p t j
  · exact L.up_leaf_suffix p s j
  · exact L.up_leaf p b j

/-- The isolated zero-base routine at an owner. NAMED INPUT: `t_hi`, `nb_F`. -/
structure OwnerRow (L : Layout D) where
  T : Type
  N : Type
  t : P → (D → Ans) → T
  nb : P → (D → Ans) → N
  exitOne : T → N → Prop
  t_hi : ∀ p (y y' : D → Ans), (∀ d ∈ upperHiLeaf L, y d = y' d) → t p y = t p y'
  nb_F : ∀ p (y y' : D → Ans), (∀ d ∈ L.leaf.F p, y d = y' d) → nb p y = nb p y'

namespace OwnerRow
variable {L : Layout D} (U : OwnerRow L)

/-- §4.1 at an owner: no finite first exit with return one (nontermination included). -/
def W (p : P) (y : D → Ans) : Prop := ¬ U.exitOne (U.t p y) (U.nb p y)

theorem W_congr {p : P} {y y' : D → Ans} (h : ∀ d ∈ L.leaf.F p, y d = y' d) :
    U.W p y ↔ U.W p y' := by
  unfold W
  rw [U.t_hi p y y' fun d hd => h d (upperHiLeaf_le L p hd), U.nb_F p y y' h]
end OwnerRow

/-- The Witness with W* on all four rows. -/
def wfull (L : Layout D) (Ut : UpperRow L.top (upperHiTop L))
    (Us : UpperRow L.suffix (upperHiSuffix L)) (Ub : UpperRow L.branch (upperHiBranch L))
    (Uo : OwnerRow L) : Witness D :=
  wstar L Ut Us Ub Uo.W

theorem mem_leafField (L : Layout D) (Ut : UpperRow L.top (upperHiTop L))
    (Us : UpperRow L.suffix (upperHiSuffix L)) (Ub : UpperRow L.branch (upperHiBranch L))
    (Uo : OwnerRow L) (x : D → Ans) (p : P) :
    p ∈ leafField L (wfull L Ut Us Ub Uo) x ↔
      (¬ Ub.W p.2 x ∧ ¬ Us.W p.2.2 x ∧ ¬ Ut.W p.2.2.2 x) ∧ Uo.W p x := by
  unfold wfull
  simp only [leafField, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [clear_wstar]
  constructor
  · rintro ⟨hc, y, hy, w⟩
    exact ⟨hc, (Uo.W_congr hy).1 w⟩
  · rintro ⟨hc, w⟩
    exact ⟨hc, x, fun _ _ => rfl, w⟩

/-- `law_rows` at the full W* witness. -/
theorem law_wfull (L : SecretKey → Layout D)
    (Ut : Alias29.U2754.Images.RawTable → ∀ sk, UpperRow (L sk).top (upperHiTop (L sk)))
    (Us : Alias29.U2754.Images.RawTable → ∀ sk, UpperRow (L sk).suffix (upperHiSuffix (L sk)))
    (Ub : Alias29.U2754.Images.RawTable → ∀ sk, UpperRow (L sk).branch (upperHiBranch (L sk)))
    (Uo : Alias29.U2754.Images.RawTable → ∀ sk, OwnerRow (L sk))
    (h : ∀ ρ ∈ support nu, FirstPasses L fun sk => wfull (L sk) (Ut ρ sk) (Us ρ sk) (Ub ρ sk) (Uo ρ sk)) :
    Laws (avgKeys nu (original D))
      (productFail L fun ρ sk => wfull (L sk) (Ut ρ sk) (Us ρ sk) (Ub ρ sk) (Uo ρ sk)) :=
  law_rows L _ h

end
end Uniform2752.Reuse.Mask
