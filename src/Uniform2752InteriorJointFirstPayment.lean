import Uniform2752InteriorJointTripleRow
import Uniform2752InteriorJointFrontRead
import Uniform2752InteriorBandFramePayment

/-! JointFirstPayment2752 (InteriorJointFourClosure2752 §3.3 step 12.B, M7),
triple branch. When the first slot is a triple slot, each first-root marker
product is a three-arc list of one class, the triple `upperRef` row bounds
its falling products (`tripleRow`), and `Frame.triple_payment` turns this
into the payment `discountedMass` takes, at the actual first rate
`firstPrice F.early F.late c e = F.rate c e` (`firstRate`).
The nontriple branch needs M6 and is not here.

Hypotheses of `firstTriple` and what discharges them:
* `h`: `L.model.Hyp H P`, the selection hypothesis (`Layout.hyp`).
* `dst`: `f.Destinations L D`, from `Family.destinations` when `L` is a
  `Family.layout`.
* `rep`: first-root markers are represented by their arcs and lie in
  `Direct.early`, from `Family.represent` and the definition of `markers`.
* `one`: the layout charges first-root markers at most one (definition of
  `coeff` at `L.first`).
* `xs`, `inj`, `shape`: first-root markers are distinct three-arc lists of the
  class `classLists a j` (definition of `markers` at `L.first` on a triple
  slot). -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct
open Finset BandSites RootElim Uniform2752InteriorBandSieveUpperRef
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {ι : Type} [Fintype ι]

theorem firstTriple {f : Frame} {L : Layout ι} {D : Finset Slot} {H : Slot → ℚ} {P : ι → ℚ}
    (h : L.model.Hyp H P) (dst : f.Destinations L D) (x : ι → Arc)
    (rep : ∀ m ∈ L.model.Mon L.first, f.Represents L x m ∧ m.image x ⊆ Direct.early)
    (one : ∀ m ∈ L.model.Mon L.first, L.coeff L.first m ≤ 1)
    (q a : ℕ) (K : ℕ → ℕ) (j : Fin 6) (xs : Finset ι → List Arc)
    (inj : Set.InjOn xs (L.model.Mon L.first))
    (shape : ∀ m ∈ L.model.Mon L.first, m.card = 3 ∧ xs m ∈ classLists a j)
    (F : Uniform2752InteriorBandFirstTerms.Front) (c e : ℕ) :
    f.Payment L D true (((upperRef q (F.rate c e) a true K).getD (j.val+1) 0 : ℚ) / SCALE)
      (BandOrder.firstPrice F.early F.late c e) := by
  refine Frame.triple_payment h dst rep ?_
  rw [Uniform2752InteriorBandRates.firstRate]
  refine le_trans (sum_le_sum fun m hm => ?_)
    (tripleRow (L.model.Mon L.first) q (F.rate c e) a K j xs inj shape)
  unfold Model.baseCost
  have fall : 0 ≤ Model.falling ((F.rate c e : ℕ) : ℚ) L.model.B m.card := by
    unfold Model.falling
    refine div_nonneg (prod_nonneg fun i _ => le_max_right _ _) ?_
    exact pow_nonneg (by change (0 : ℚ) ≤ 2048; norm_num) _
  calc L.model.κ L.first m * Model.falling ((F.rate c e : ℕ) : ℚ) L.model.B m.card
      ≤ 1 * Model.falling ((F.rate c e : ℕ) : ℚ) L.model.B m.card :=
        mul_le_mul_of_nonneg_right (one m hm) fall
    _ = Model.falling ((F.rate c e : ℕ) : ℚ) 2048 m.card := one_mul _

#print axioms firstTriple
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct
