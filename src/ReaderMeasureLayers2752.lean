import ReaderMeasureChain2752
import Uniform2752ReaderPhysicalSchedule

/-! Four-layer specialization on a finite footprint.
See ReaderMeasureSpace2752, The four-layer finite domain. -/
namespace Uniform2752.Reader.Prep.Measure.Chain
open ShrincsGolf Alias29.U2754.Images Uniform2752.Reader.PlaceLayers
open Uniform2752.Reader.Program Uniform2752.Reader.Schedule
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 23000
attribute [local irreducible] Bank.book allTrees total

variable (sk : SecretKey) (x y : Table)

theorem all_stable (words : ∀ k, k < total → x ((allSched sk).d0 k) = y ((allSched sk).d0 k))
    (away : ∀ q ∈ queryList ((allSched sk).placeUpTo total x) (allTrees sk),
      cls q = none → x q = y q) :
    (allSched sk).permutation x = (allSched sk).permutation y :=
  stable cls (stepL 3 0 0 0 0 [] 0) (allTrees sk) total
    (fun u => (good_all sk u).1) (fun u => (good_all sk u).2) x y words away

variable {D : Finset Query} (hb : Bank.book ⊆ D)
include hb in
theorem internal (d : D) : (allSched sk).permutation x d.val ∈ D := by
  let s := allSched sk
  change s.move x d.val ∈ D
  cases h : s.cls d.val with
  | none => simpa only [Sched.move,h] using d.property
  | some k =>
    by_cases hk : k < s.n
    · rw [s.move_on x k hk _ h]
      have c := s.turn_class x k hk _ h
      have e : cls (s.turn x k d.val) = some k :=
        (congrFun (allSched_cls sk).symm _).trans c
      have parsed := (actualUpper (fun _ => False)).parsed (s.turn x k d.val)
        (by change (cls (s.turn x k d.val)).isSome = true; rw [e]; rfl)
      exact hb (Bank.included parsed.1)
    · simpa only [Sched.move,h,if_neg hk] using d.property

def finite : Equiv.Perm (↥D) where
  toFun d := ⟨(allSched sk).permutation x d.val,internal sk x hb d⟩
  invFun d := ⟨(allSched sk).permutation x d.val,internal sk x hb d⟩
  left_inv d := Subtype.ext ((allSched sk).move_twice x d.val)
  right_inv d := Subtype.ext ((allSched sk).move_twice x d.val)

theorem finite_stable (words : ∀ k, k < total → x ((allSched sk).d0 k) = y ((allSched sk).d0 k))
    (away : ∀ q ∈ queryList ((allSched sk).placeUpTo total x) (allTrees sk),
      cls q = none → x q = y q) :
    finite sk x hb = finite sk y hb :=
  Equiv.ext fun d => Subtype.ext (congrArg (fun e : Equiv.Perm Query => e d.val)
    (all_stable sk x y words away))

#print axioms all_stable
#print axioms internal
#print axioms finite
#print axioms finite_stable
end
end Uniform2752.Reader.Prep.Measure.Chain
