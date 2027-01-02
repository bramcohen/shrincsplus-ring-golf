import Uniform2752NonceUndo

/-! Prove inverse placement restores every classified ordinary answer. See NonceCount2752.md. -/
namespace Uniform2752.Reader.PM.UpperWalk
open ShrincsGolf OracleComp
open Uniform2752.Reader.PlaceLayers
open Uniform2752.Reader.Program
open Alias29.Images.Tree (seed128)
open Alias29.U2754.Images
open Uniform2752.KeyTreeSep (QAll)
open Uniform2752.Reader.Prep.Measure (Snapshot)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
set_option synthInstance.maxSize 35000
set_option exponentiation.threshold 10000
attribute [local semireducible] QAll
attribute [local irreducible] Bank.book allTrees total

open Uniform2752.Reader.Prep.Measure (spare)
open Uniform2752.Reader.Schedule (Sched)

variable (r : RawTable) (x : Hash) {D : Finset Query} (hb : Bank.book ⊆ D)

theorem sameWalk :
    queryList ((undo r x D).placed hb) (allTrees 0) =
      queryList (mix (rawRef r) x) (allTrees 0) := by
  apply _root_.Uniform2752.Reader.Prep.Measure.Chain.same cls (feedAt r x) _ _ _ (fedUndo r x hb) (fedMixed r x)
  intro q hq off
  rcases listed _ (allowed 0) ((undo r x D).placed hb) q hq with ⟨k,hk⟩ | ⟨a,rfl⟩
  · rw [off] at hk
    contradiction
  · simp only [mix,off,Option.isSome_none,Bool.false_eq_true,if_false]
    exact placedAt (undo r x D) hb a

theorem sameTP (k : ℕ) :
    (allSched 0).tp k ((undo r x D).placed hb) =
      (allSched 0).tp k (mix (rawRef r) x) := by
  rw [allSched_tp,allSched_tp]
  unfold kth
  rw [sameWalk]

theorem sameMove (q : Query) :
    unmove r x q = (allSched 0).move ((undo r x D).reference hb) q := by
  unfold unmove Sched.move
  rw [allSched_cls,allSched_n]
  cases cls q with
  | none => rfl
  | some k =>
    have e := sameTP r x hb k
    unfold Snapshot.placed at e
    simp only [Sched.turn,allSched_n,e]

theorem movedClass (q : Query) (k : ℕ) (c : cls q = some k) :
    cls ((allSched 0).move ((undo r x D).reference hb) q) = some k := by
  let s := allSched 0
  have h : s.cls q = some k := (congrFun (allSched_cls 0) _).trans c
  by_cases hk : k < s.n
  · change s.cls (s.move ((undo r x D).reference hb) q) = some k
    rw [s.move_on _ k hk q h]
    exact s.turn_class _ k hk q h
  · change s.cls (s.move ((undo r x D).reference hb) q) = some k
    simp only [Sched.move,h,if_neg hk]

theorem undoPlaced (q : Query) (k : ℕ) (c : cls q = some k) :
    (undo r x D).placed hb q = x q := by
  let u := undo r x D
  let z := u.reference hb
  let s := allSched 0
  calc
    _ = z (s.move z q) := s.placed_value z q
    _ = x (unmove r x (s.move z q)) := referenceAt r x hb _ k (movedClass r x hb q k c)
    _ = x q := by
      rw [sameMove r x hb]
      exact congrArg x (s.move_twice z q)

#print axioms sameWalk
#print axioms sameTP
#print axioms sameMove
#print axioms movedClass
#print axioms undoPlaced

end
end Uniform2752.Reader.PM.UpperWalk
