import Uniform2752NonceUpperTrace

/-! Read only classified entries on the old trace. See NonceRun2752.md. -/
namespace Uniform2752.Reader.PM.UpperWalk
open ShrincsGolf OracleComp
open Uniform2752.Reader.PlaceLayers
open Uniform2752.Reader.Program
open Alias29.U2752.MaskClasses (hG)
open Alias29.U2754.Images
open Short2755.Primary.RootGame.FitsCert (P)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
attribute [local irreducible] Bank.book allTrees
open scoped Classical
noncomputable section

def mix (ref x : Hash) : Hash := fun q => if (cls q).isSome then x q else ref q

theorem mixEq {D : Finset Query} (hb : Bank.book ⊆ D)
    (ref : Hash) (p : P) (x y : Hash)
    (same : ∀ q ∈ D, Away p q → x q = y q) : mix ref x = mix ref y := by
  funext q
  unfold mix
  cases e : cls q with
  | none => rfl
  | some k =>
    have g := step e
    have away : Away p q := by unfold Away; rw [hG q g]; simp
    exact same q (hb (bank g)) away

theorem onList (x y : Hash) {α : Type} (f : OracleComp HashSpec α)
    (same : ∀ q ∈ queryList x f, x q = y q) :
    queryList x f = queryList y f := by
  induction f using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q k ih =>
    rw [queryList_cons] at same
    have e := same q (by simp)
    rw [queryList_cons,queryList_cons,← e]
    exact congrArg (List.cons q) (ih (x q) (fun r hr => same r (List.mem_cons_of_mem _ hr)))

theorem fixed (sk : SecretKey) (x : Hash) (q : Query)
    (hq : q ∈ queryList x (allTrees sk)) {j : ℕ} (hj : cls q = some j) :
    packet sk x q = q := by
  have h : q ∈ classified cls (queryList x (allTrees sk)) :=
    List.mem_filter.mpr ⟨hq,by simp [hj]⟩
  obtain ⟨k,hk,eq⟩ := List.mem_iff_getElem.mp h
  have atK : (classified cls (queryList x (allTrees sk)))[k]? = some q := by
    rw [List.getElem?_eq_getElem hk,eq]
  have idx := ordered_get cls _ 0 k q (good_all sk x).1 atK
  rw [hj,Nat.zero_add] at idx
  have jk : j = k := Option.some.inj idx
  subst k
  unfold packet
  rw [hj]
  change (allSched sk).tp j x = q
  rw [allSched_tp,kth,atK] <;> rfl

theorem transfer (sk : SecretKey) (ref x y : Hash)
    (same : ∀ q k, cls q = some k → packet sk (mix ref x) q = q → x q = y q) :
    packet sk (mix ref x) = packet sk (mix ref y) := by
  have eq : queryList (mix ref x) (allTrees sk) = queryList (mix ref y) (allTrees sk) := by
    apply onList
    intro q h
    unfold mix
    cases e : cls q with
    | none => rfl
    | some k => exact same q k e (fixed sk (mix ref x) q h e)
  funext q
  unfold packet
  cases cls q with
  | none => rfl
  | some k =>
    change (allSched sk).tp k (mix ref x) = (allSched sk).tp k (mix ref y)
    rw [allSched_tp,allSched_tp]
    unfold kth
    rw [eq]

#print axioms mixEq
#print axioms onList
#print axioms fixed
#print axioms transfer
end
end Uniform2752.Reader.PM.UpperWalk
