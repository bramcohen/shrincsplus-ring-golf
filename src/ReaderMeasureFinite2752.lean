import ReaderMeasureLayers2752

/-! Pointwise interpretation of the existing finiteSchedule.
See ReaderMeasureSpace2752, The four-layer finite domain. -/
namespace Uniform2752.Reader.Prep.Measure.Chain
open ShrincsGolf Alias29.U2754.Images Uniform2752.Reader.PlaceLayers
open Uniform2752.Reader.Schedule Uniform2752.Reuse.Mask
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
attribute [local irreducible] Bank.book allTrees total runDomain2752

variable (sk : SecretKey) (adv : Adversary Alias29.U2752.images2752.sizes)
    (D : Finset Query) (hd : runDomain2752 adv ⊆ D) (outside : Table)
    (x : D → BitVec 256)

theorem finite_value (d : D) :
    (finiteSchedule sk adv D hd outside).placeUpTo total x d =
      x (finite (D := D) sk (Sched.extend D outside x) (fun _ h => hd (book_sub adv h)) d) := by
  let z := Sched.extend D outside x
  let σ := finite (D := D) sk z (fun _ h => hd (book_sub adv h))
  calc
    _ = Sched.extend D outside ((finiteSchedule sk adv D hd outside).placeUpTo total x) d.val :=
      (Sched.extend_in D outside _ d).symm
    _ = (allSched sk).placeUpTo total z d.val :=
      congrFun (placed_extension sk adv D hd outside total x) d.val
    _ = z (σ d).val := (allSched sk).placed_value z d.val
    _ = x (σ d) := Sched.extend_in D outside x (σ d)

theorem source_value (d : D) :
    let σ := finite (D := D) sk (Sched.extend D outside x) (fun _ h => hd (book_sub adv h))
    (finiteSchedule sk adv D hd outside).placeUpTo total x (σ.symm d) = x d := by
  intro σ
  exact (finite_value sk adv D hd outside x (σ.symm d)).trans
    (congrArg x (σ.apply_symm_apply d))

#print axioms finite_value
#print axioms source_value
end
end Uniform2752.Reader.Prep.Measure.Chain
