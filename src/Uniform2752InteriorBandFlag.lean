import Uniform2752InteriorBandMix
import Uniform2752InteriorBandRowCheck

/-! Compare the ordinary and first-date branches of qflagStep.
When the right child is absent, both responses use the left child. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
open Uniform2752InteriorBandValue Uniform2752InteriorBandTargets
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

def children (V : QFlags) (f : ℕ) : QVec × QVec :=
  let l := (qlookup V (2*f%8)).getD []
  (l,(qlookup V ((2*f+1)%8)).getD l)

def changes (V : QFlags) (Z : QChanges) (fi : FlagIn) : List Change :=
  (0,qadvance fi.plain V fi.f) ::
    (Z.map (fun dz => (dz.1,qadvance fi.plain dz.2 fi.f)) ++
      fi.locals.map (fun p => (p.1,qadvance p.2 V fi.f)))

theorem plain_at (den front c : ℕ) (V : QFlags) (Z : QChanges) (fi : FlagIn) (b : Bool) :
    component b (qat (qflagStep den front V Z false fi).1 c) =
    component b (qadvRow (children V fi.f).1 (children V fi.f).2 (fi.plain.getD c [])) / den := by
  simp only [qflagStep,Bool.false_eq_true,if_false,scale_at,advance_at,children]

theorem first_at (den front c : ℕ) (V : QFlags) (Z : QChanges) (fi : FlagIn) (b : Bool)
    (hc : c < fi.mix.length) :
    component b (qat (qflagStep den front V Z true fi).1 c) =
      component b (qmixRow (changes V Z fi) c (fi.mix.getD c [])) / ((den*front:ℕ):ℚ) := by
  simp only [qflagStep,if_true,scale_at]
  have len : c < fi.mix.zipIdx.length := by simpa using hc
  simp [qat,List.getD,List.getElem?_map,List.getElem?_eq_getElem len,
    List.getElem?_eq_getElem hc,List.getElem_zipIdx,changes]

theorem first_bound (den front c : ℕ) (V : QFlags) (Z : QChanges) (fi : FlagIn) (b : Bool)
    (hc : c < fi.mix.length) (H : ℕ → ℚ) (cost : Change → ℚ)
    (H0 : ∀ d ∈ changes V Z fi, 0 ≤ H d.1)
    (cost0 : ∀ d ∈ changes V Z fi, 0 ≤ cost d)
    (cap : ∀ d, H d ≤ (((fi.mix.getD c []).getD d 0 : ℕ) : ℚ) / front)
    (bound : ∀ d ∈ changes V Z fi, cost d ≤ component b (qat d.2 c) / den) :
    ((changes V Z fi).map fun d => cost d * H d.1).sum ≤
      component b (qat (qflagStep den front V Z true fi).1 c) := by
  rw [first_at _ _ _ _ _ _ _ hc]
  exact mix_bound _ _ _ _ _ _ _ _ H0 cost0 (fun d _ => cap d.1) bound

#print axioms plain_at
#print axioms first_bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
