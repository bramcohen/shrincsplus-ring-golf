import Uniform2752NonceUpperMix
import ReaderMeasureFamilies2752

/-! Recover the normalized schedule from its coefficient table and physical cells.
See NonceRun2752.md. -/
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

theorem listed {sk : SecretKey} {α : Type} (f : OracleComp HashSpec α)
    (good : QAll (Allowed sk) f) (x : Hash) : ∀ q ∈ queryList x f, Allowed sk q := by
  induction f using OracleComp.inductionOn with
  | pure a => simp
  | query_bind q k ih =>
    change Allowed sk q ∧ ∀ a, QAll (Allowed sk) (k a) at good
    rw [queryList_cons]
    intro r hr
    rcases List.mem_cons.mp hr with rfl | h
    · exact good.1
    · exact ih (x q) (good.2 _) r h

def rawRef (r : RawTable) (q : Query) : BitVec 256 :=
  if h : ∃ a, request (seed128 0) a = q then scatter r h.choose else 0

theorem rawAt (r : RawTable) (a : Address) :
    rawRef r (request (seed128 0) a) = scatter r a := by
  have h : ∃ i, request (seed128 0) i = request (seed128 0) a := ⟨a,rfl⟩
  rw [rawRef,dif_pos h,distinct (seed128 0) h.choose_spec]

variable {D : Finset Query} {coin : Uniform2752.Reader.Prep.Draw} (u : Snapshot D coin) (hb : Bank.book ⊆ D)

theorem placedAt (a : Address) :
    u.placed hb (request (seed128 0) a) = rawRef u.raw (request (seed128 0) a) := by
  have off : cls (request (seed128 0) a) = none :=
    cls_prfL false a.1.1.val a.1.2.1.val a.1.2.2.val a.2.val (seed128 0)
  have eq : (fun i => u.reference hb (request (seed128 0) i)) = scatter u.raw := by
    apply gather_bij.1
    exact (u.gather_at hb 0 (fun d => (u.retained d).getD 0)).trans
      ((Equiv.ofBijective gather gather_bij).apply_symm_apply u.raw).symm
  rw [rawAt,Snapshot.placed,(allSched 0).placed_off]
  · exact congrFun eq a
  · intro j _
    rw [allSched_cls,off]
    simp

theorem recover (x : Hash)
    (onTrue : ∀ q k, cls q = some k → u.packet hb q = q → u.placed hb q = x q) :
    u.packet hb = packet 0 (mix (rawRef u.raw) x) := by
  have eq : queryList (u.placed hb) (allTrees 0) =
      queryList (mix (rawRef u.raw) x) (allTrees 0) := by
    apply onList
    intro q h
    rcases listed _ (allowed 0) (u.placed hb) q h with ⟨k,hk⟩ | ⟨a,rfl⟩
    · have yes : (cls q).isSome = true := by rw [hk] <;> rfl
      rw [mix,if_pos yes]
      exact onTrue q k hk (fixed 0 (u.placed hb) q h hk)
    · have no : cls (request (seed128 0) a) = none := cls_prfL false a.1.1.val a.1.2.1.val a.1.2.2.val a.2.val (seed128 0)
      simp only [mix,no,Option.isSome_none,Bool.false_eq_true,if_false]
      exact placedAt u hb a
  funext q
  unfold Snapshot.packet packet
  cases cls q with
  | none => rfl
  | some k =>
    change (allSched 0).tp k (u.placed hb) =
      (allSched 0).tp k (mix (rawRef u.raw) x)
    rw [allSched_tp,allSched_tp]
    unfold kth
    rw [eq]

#print axioms listed
#print axioms rawAt
#print axioms placedAt
#print axioms recover
end
end Uniform2752.Reader.PM.UpperWalk
