import Uniform2752NonceUpperReference

/-! Invert the normalized swap at every distinguished cell. See NonceCount2752.md. -/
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

variable (r : RawTable) (x : Hash)

def unmove (q : Query) : Query :=
  match cls q with
  | none => q
  | some k => if k < total then Equiv.swap ((allSched 0).tp k (mix (rawRef r) x))
      ((allSched 0).d0 k) q else q

def undo (D : Finset Query) : Snapshot D (spare Unit) :=
  ⟨r,fun _ => 0,fun d => some (x (unmove r x d.val))⟩

variable {D : Finset Query} (hb : Bank.book ⊆ D)

theorem referenceAt (q : Query) (k : ℕ) (c : cls q = some k) :
    (undo r x D).reference hb q = x (unmove r x q) := by
  have mem := hb (bank (step c))
  have off (a : Address) : request (seed128 0) a ≠ q := by
    intro eq
    have no : cls (request (seed128 0) a) = none :=
      cls_prfL false a.1.1.val a.1.2.1.val a.1.2.2.val a.2.val (seed128 0)
    rw [eq,c] at no
    contradiction
  simp only [Snapshot.reference,Snapshot.installed,Uniform2752.Reader.Prep.Measure.Proposal.input,
    Alias29.U2752.Coupled.fillFree,dif_pos mem]
  exact untouched (seed128 0) D (Snapshot.cover hb 0) r
    (fun d => ((undo r x D).retained d).getD 0) ⟨q,mem⟩ off

def feedAt (k : ℕ) := x ((allSched 0).tp k (mix (rawRef r) x))

theorem distinguishedAt (k : ℕ) (hk : k < total) :
    (undo r x D).reference hb ((allSched 0).d0 k) = feedAt r x k := by
  have c : cls ((allSched 0).d0 k) = some k :=
    (congrFun (allSched_cls 0).symm _).trans ((allSched 0).hd0 k hk)
  rw [referenceAt r x hb _ k c]
  simp only [unmove,c,if_pos hk,Equiv.swap_apply_right,feedAt]

theorem fedMixed :
    _root_.Uniform2752.Reader.Prep.Measure.Chain.Fed cls (feedAt r x) (mix (rawRef r) x)
      (queryList (mix (rawRef r) x) (allTrees 0)) := by
  intro q h k c
  have e := fixed 0 (mix (rawRef r) x) q h c
  rw [packet,c] at e
  change (allSched 0).tp k (mix (rawRef r) x) = q at e
  rw [feedAt,e,mix,c]
  rfl

theorem fedUndo :
    _root_.Uniform2752.Reader.Prep.Measure.Chain.Fed cls (feedAt r x) ((undo r x D).placed hb)
      (queryList ((undo r x D).placed hb) (allTrees 0)) :=
  _root_.Uniform2752.Reader.Prep.Measure.Chain.fed cls (feedAt r x) (stepL 3 0 0 0 0 [] 0) (allTrees 0) total
    (fun y => (good_all 0 y).1) (fun y => (good_all 0 y).2)
    ((undo r x D).reference hb) (distinguishedAt r x hb)

#print axioms referenceAt
#print axioms distinguishedAt
#print axioms fedMixed
#print axioms fedUndo

end
end Uniform2752.Reader.PM.UpperWalk
