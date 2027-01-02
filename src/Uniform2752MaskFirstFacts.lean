import Uniform2752FinalPTops2752
/-!
# FirstPasses at the W* witness from LocalRows' per-row facts

LocalRows §5: off `short` and off `stops` the isolated search issues, so no upper witness has a
completed zero, and at an owner the bit is one (a finite first exit with return one). This module
turns exactly these per-row facts into `FirstPass`es at the W* witness, so `fp` of the concrete
tops (`Uniform2752FinalPTops2752`) is built from them.

* `UpperFacts R U a x ℓ`: the §2 construction (`sp`, `short`, `pairs`, `carry`), the loss bound
  `loss`, and MACHINE PREMISE `issue`: off `short`, if `exhausted … = false` (no stop) then
  `(e a x, v) ∉ zeros a` (no completed zero on this block).
* `OwnerFacts L Uo p x`: the same with MACHINE PREMISE `issue`: off `short` and off `stops`,
  `exitOne (t p x) (nb p (install x v))` (the isolated search exits at one).
* `UpperFacts.firstPass`, `OwnerFacts.firstPass`: the `FirstPass` for the B of `FirstPasses` at
  `wfull`. They use `UpperRow.mem_field`, `W_install` and `mem_leafField`, and need the blocks
  outside the held data (`Hi`): `hoff_*` prove this for every `Classes.layoutWith`
  (in particular `layoutDeep`).
* `firstPasses_of_facts`, `law_of_facts`: `FirstPasses (L2752 D) (W2752 … ρ)` at every ρ, and the
  key law, from the facts.

Remaining inputs: the four families of facts (their `issue` fields are LocalRows §§4–5's machine
argument; `loss` is §§3.3–3.4) and the W* data `Ut Us Ub Uo` of `Uniform2752FinalPTops2752`.
-/
namespace Uniform2752.Reuse.Mask
open Alias29.Shortage Alias29.Shortage.Keys
open ShrincsGolf Finset
open Short2755.Primary.RootGame.Alias29.External.Experiment
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail
open Short2755.Primary.RootGame.FitsCert
open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Match (pr)
open Uniform2752.CarryPath (Policy Table)
open Uniform2752.CountScreen (data newCT)
open Alias29.SignRetry (exhausted)
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 40000

variable {D : Finset Query}

/-- LocalRows' per-row facts at an upper address. -/
structure UpperFacts {A : Type} {R : RowLayout D A} {Hi : Set D} (U : UpperRow R Hi) (a : A)
    (x : D → Ans) (ℓ : ℕ) where
  sp : DrawSplit (R.J a)
  short : (sp.N → Ans) → Prop
  pairs : ∀ p, ¬ short p → (Fin (data ℓ).offers ↪ Fin (2 ^ 256))
  carry : Fin (newCT ℓ)
  loss : pr (fun v : R.J a → Ans => short (sp.equiv v).1) ≤ (Uniform2753.CountScreen.Rates.loss ℓ : ℝ)
  issue : ∀ v (h : ¬ short (sp.equiv v).1),
    exhausted (unitPolicy ℓ carry).step (data ℓ).offers 14 ()
      (fun t => BitVec.ofFin ((sp.equiv v).2 (pairs _ h t))) = false →
    (U.e a x, v) ∉ U.zeros a

def UpperFacts.firstPass {A : Type} [Fintype A] {R : RowLayout D A} {Hi : Set D} {U : UpperRow R Hi}
    {a : A} {x : D → Ans} {ℓ : ℕ} (f : UpperFacts U a x ℓ) (hHi : ∀ a, Hi ⊆ R.F a)
    (hoff : ∀ j, R.block a j ∉ Hi) :
    FirstPass ℓ (R.J a) (fun v => a ∈ field R.F U.W ((R.place a).install x v)) where
  sp := f.sp
  short := f.short
  pairs := f.pairs
  carry := f.carry
  first v h hB := by
    rw [U.mem_field hHi, U.W_install hoff] at hB
    by_contra hne
    exact f.issue v h (by simpa using hne) hB.2
  loss := f.loss

/-- LocalRows' per-row facts at an owner. -/
structure OwnerFacts {L : Layout D} (Uo : OwnerRow L) (p : P) (x : D → Ans) where
  sp : DrawSplit (L.leaf.J p)
  short : (sp.N → Ans) → Prop
  pairs : ∀ q, ¬ short q → (Fin (data 0).offers ↪ Fin (2 ^ 256))
  carry : Fin (newCT 0)
  loss : pr (fun v : L.leaf.J p → Ans => short (sp.equiv v).1) ≤
    (Uniform2753.CountScreen.Rates.loss 0 : ℝ)
  issue : ∀ v (h : ¬ short (sp.equiv v).1),
    exhausted (unitPolicy 0 carry).step (data 0).offers 14 ()
      (fun t => BitVec.ofFin ((sp.equiv v).2 (pairs _ h t))) = false →
    Uo.exitOne (Uo.t p x) (Uo.nb p ((L.leaf.place p).install x v))

def OwnerFacts.firstPass {L : Layout D} {Uo : OwnerRow L} {p : P} {x : D → Ans}
    (Ut : UpperRow L.top (upperHiTop L)) (Us : UpperRow L.suffix (upperHiSuffix L))
    (Ub : UpperRow L.branch (upperHiBranch L)) (f : OwnerFacts Uo p x)
    (hoff : ∀ j, L.leaf.block p j ∉ upperHiLeaf L) :
    FirstPass 0 (L.leaf.J p) (fun v => p ∈ leafField L (wfull L Ut Us Ub Uo) ((L.leaf.place p).install x v)) where
  sp := f.sp
  short := f.short
  pairs := f.pairs
  carry := f.carry
  first v h hB := by
    rw [mem_leafField] at hB
    have ht : Uo.t p ((L.leaf.place p).install x v) = Uo.t p x :=
      Uo.t_hi p _ x fun d hd => install_off L.leaf p x v d fun j e => hoff j (e ▸ hd)
    have hw := hB.2
    unfold OwnerRow.W at hw
    rw [ht] at hw
    by_contra hne
    exact hw (f.issue v h (by simpa using hne))
  loss := f.loss

namespace Classes
variable (C : Classes) (D : Finset Query) (X : P → Set Query) (hX : ∀ p q, q ∈ X p → C.row q = none)

theorem hoff_top (t : Fin 412) (j : (C.layoutWith D X hX).top.J t) :
    (C.layoutWith D X hX).top.block t j ∉ upperHiTop (C.layoutWith D X hX) := by
  intro h
  have hj : C.row ((C.layoutWith D X hX).top.block t j).1 = some (.top t) := j.2
  have := C.hG _ h
  rw [hj] at this; cases this

theorem hoff_suffix (s : Tail) (j : (C.layoutWith D X hX).suffix.J s) :
    (C.layoutWith D X hX).suffix.block s j ∉ upperHiSuffix (C.layoutWith D X hX) := by
  have hj : C.row ((C.layoutWith D X hX).suffix.block s j).1 = some (.suffix s) := j.2
  rintro (h | ⟨t, j', e⟩)
  · have := C.hG _ h
    rw [hj] at this; cases this
  · have h1 : C.row ((C.layoutWith D X hX).top.block t j').1 = some (.top t) := j'.2
    rw [e, hj] at h1; cases h1

theorem hoff_branch (b : Branch) (j : (C.layoutWith D X hX).branch.J b) :
    (C.layoutWith D X hX).branch.block b j ∉ upperHiBranch (C.layoutWith D X hX) := by
  have hj : C.row ((C.layoutWith D X hX).branch.block b j).1 = some (.branch b) := j.2
  rintro ((h | ⟨t, j', e⟩) | ⟨s, j', e⟩)
  · have := C.hG _ h
    rw [hj] at this; cases this
  · have h1 : C.row ((C.layoutWith D X hX).top.block t j').1 = some (.top t) := j'.2
    rw [e, hj] at h1; cases h1
  · have h1 : C.row ((C.layoutWith D X hX).suffix.block s j').1 = some (.suffix s) := j'.2
    rw [e, hj] at h1; cases h1

theorem hoff_leaf (p : P) (j : (C.layoutWith D X hX).leaf.J p) :
    (C.layoutWith D X hX).leaf.block p j ∉ upperHiLeaf (C.layoutWith D X hX) := by
  have hj : C.row ((C.layoutWith D X hX).leaf.block p j).1 = some (.leaf p) := j.2
  rintro (((h | ⟨t, j', e⟩) | ⟨s, j', e⟩) | ⟨b, j', e⟩)
  · have := C.hG _ h
    rw [hj] at this; cases this
  · have h1 : C.row ((C.layoutWith D X hX).top.block t j').1 = some (.top t) := j'.2
    rw [e, hj] at h1; cases h1
  · have h1 : C.row ((C.layoutWith D X hX).suffix.block s j').1 = some (.suffix s) := j'.2
    rw [e, hj] at h1; cases h1
  · have h1 : C.row ((C.layoutWith D X hX).branch.block b j').1 = some (.branch b) := j'.2
    rw [e, hj] at h1; cases h1

end Classes

section
variable {D : Finset Query}
    (Ut : Alias29.U2754.Images.RawTable → SecretKey → UpperRow (layoutDeep D).top (upperHiTop (layoutDeep D)))
    (Us : Alias29.U2754.Images.RawTable → SecretKey → UpperRow (layoutDeep D).suffix (upperHiSuffix (layoutDeep D)))
    (Ub : Alias29.U2754.Images.RawTable → SecretKey → UpperRow (layoutDeep D).branch (upperHiBranch (layoutDeep D)))
    (Uo : Alias29.U2754.Images.RawTable → SecretKey → OwnerRow (layoutDeep D))

/-- `FirstPasses` at the concrete mask from the per-row facts. -/
def firstPasses_of_facts (ρ : Alias29.U2754.Images.RawTable)
    (ft : ∀ sk t x, UpperFacts (Ut ρ sk) t x 3) (fs : ∀ sk s x, UpperFacts (Us ρ sk) s x 2)
    (fb : ∀ sk b x, UpperFacts (Ub ρ sk) b x 1) (fo : ∀ sk p x, OwnerFacts (Uo ρ sk) p x) :
    FirstPasses (L2752 D) (W2752 Ut Us Ub Uo ρ) where
  leaf sk p x := (fo sk p x).firstPass (Ut ρ sk) (Us ρ sk) (Ub ρ sk)
    (Classes.hoff_leaf _ D deepAt deep_classes_none p)
  branch sk b x := (fb sk b x).firstPass (upperHiBranch_le _)
    (Classes.hoff_branch _ D deepAt deep_classes_none b)
  suffix sk s x := (fs sk s x).firstPass (upperHiSuffix_le _)
    (Classes.hoff_suffix _ D deepAt deep_classes_none s)
  top sk t x := (ft sk t x).firstPass (upperHiTop_le _)
    (Classes.hoff_top _ D deepAt deep_classes_none t)

/-- The key law at the concrete mask from the per-row facts. -/
theorem law_of_facts
    (ft : ∀ ρ sk t x, UpperFacts (Ut ρ sk) t x 3) (fs : ∀ ρ sk s x, UpperFacts (Us ρ sk) s x 2)
    (fb : ∀ ρ sk b x, UpperFacts (Ub ρ sk) b x 1) (fo : ∀ ρ sk p x, OwnerFacts (Uo ρ sk) p x) :
    Laws (avgKeys nu (original D)) (productFail (L2752 D) (W2752 Ut Us Ub Uo)) :=
  law_installed (L2752 D) (W2752 Ut Us Ub Uo)
    (nuBounds2752 Ut Us Ub Uo fun ρ _ => firstPasses_of_facts Ut Us Ub Uo ρ (ft ρ) (fs ρ) (fb ρ) (fo ρ))
end

end
end Uniform2752.Reuse.Mask
