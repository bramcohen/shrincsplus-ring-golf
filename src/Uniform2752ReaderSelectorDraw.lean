import Uniform2752ReaderBranchDraw

/-! Count the positive selector tags. A zero-weight selector may be
routed to the idle side, where its contribution is zero. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754.Fresh
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Windows RateAudit Finset Counter92
open OracleComp OracleSpec OracleComp.EvalDist
open _root_.Alias29.U2754.Digest (Answer)
open Stopped Stopped.Reader Projection
open Uniform2754.Compiler Uniform2754.Compiler.Tape
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 10000
attribute [local irreducible] tab frame msg
open _root_.Uniform2752.Reader.Prep
open _root_.Uniform2752.Machine (Replica)
open _root_.Uniform2752.Machine.Completion (Augmented augment augment_atom augment_event jointSample)
open ShrincsGolfCandidate.Bgs4.Ext2899.R97

namespace BranchDraw
variable {K Z I J : Type} [Fintype Z] [DecidableEq K]
    (leaf : Leaves K Z) (eligible : K → Prop) (dec : Z → BitVec 256 → Option Answer)

def route (z : Z) (a : FibTab) : Choice leaf eligible dec :=
  if h : leaf.active eligible (S := fun _ => FibTab)
      (fun u => selectorLaw (dec u)) ⟨z,a⟩ then
    .inl ⟨⟨z,a⟩,h⟩
  else .inr z

def origin : Choice leaf eligible dec → Z
  | .inl b => b.val.1
  | .inr z => z

theorem origin_route (z : Z) (a : FibTab) :
    origin leaf eligible dec (route leaf eligible dec z a) = z := by
  unfold route
  split <;> rfl

variable [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (L : I × J → Type) [∀ i, Fintype (L i)] [∀ i, Nonempty (L i)]
    (loc : ∀ i j, L (i,j) → Z) (r : ∀ z, Replica (SF (dec z)))
    (freq : ∀ z, Pr[= z | jointSample L loc] = ENNReal.ofReal (leaf.p z : ℝ))

def pick := augment L loc r (route leaf eligible dec)

include freq in
theorem pick_live (b : (leaf.drawn eligible dec).B) :
    Pr[= Sum.inl b | jointSample (Augmented L r) (pick leaf eligible dec L loc r)] =
      ENNReal.ofReal ((leaf.drawn eligible dec).w b : ℝ) := by
  unfold pick
  rw [augment_atom L loc r _ _ b.val.1 b.val.2, freq, selector_prob,
    ← ENNReal.ofReal_mul (Rat.cast_nonneg.mpr (leaf.p_nn _)), ← Rat.cast_mul]
  · rfl
  · intro u a h
    rw [← origin_route leaf eligible dec u a, h]
    rfl
  · rcases b with ⟨⟨z,v⟩,hb⟩
    intro a
    constructor
    · intro h
      unfold route at h
      split at h
      · exact congrArg (fun c : (leaf.drawn eligible dec).B => c.val.2) (Sum.inl.inj h)
      · cases h
    · intro h
      subst a
      exact dif_pos hb

include freq in
theorem pick_idle (z : Z) :
    Pr[= Sum.inr z | jointSample (Augmented L r) (pick leaf eligible dec L loc r)] =
      if ¬eligible (leaf.key z) then ENNReal.ofReal (leaf.p z : ℝ) else 0 := by
  unfold pick
  rw [augment_event L loc r _ _ z, freq]
  · by_cases he : eligible (leaf.key z)
    · rw [if_neg (not_not.mpr he)]
      by_cases hp : leaf.p z = 0
      · simp [hp]
      refine mul_eq_zero_of_right _ ?_
      rw [expectedValue_def, tsum_fintype]
      refine sum_eq_zero fun a _ => ?_
      by_cases ha : (selectorLaw (dec z)).wt a = 0
      · rw [selector_prob (dec z) a, ha, Rat.cast_zero, ENNReal.ofReal_zero, zero_mul]
      have pos := mul_pos (lt_of_le_of_ne (leaf.p_nn z) (Ne.symm hp))
        (lt_of_le_of_ne ((selectorLaw (dec z)).pos a) (Ne.symm ha))
      have h : leaf.active eligible (S := fun _ => FibTab)
          (fun u => selectorLaw (dec u)) ⟨z,a⟩ := ⟨he,pos⟩
      simp [route,h]
    · have eq (a : FibTab) : route leaf eligible dec z a = .inr z := by
        exact dif_neg (fun h => he h.1)
      simp only [if_pos he, eq, if_true, Rat.cast_one, ENNReal.ofReal_one, ev_const, mul_one]
  · intro u a h
    rw [← origin_route leaf eligible dec u a, h]
    rfl

end BranchDraw
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754.Fresh
