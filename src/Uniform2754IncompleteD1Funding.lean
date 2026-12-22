import Uniform2754IncompleteD1ChosenRebate
import Uniform2754IncompleteD1StoredFee
import Uniform2754IncompleteD1ExactLayer
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.D1


open LateCount.Full.Alive LateCount.Full.Alive.Prefix
variable {q : ℕ} {j : Fin 44}

structure Funding (q : ℕ) where
  mask : Fin q → ℕ
  price : ℚ
  fee : Fin q → ℕ
  pick : ℕ → Option (Fin q)

def recipients (k : Fin 3) (a : RouteCase q j) (w : Funding q) :=
  paidSet k (dummy a.1) (fun i => dummy (a.2.1 i)) a.2.2 w.pick

structure Funded (k : Fin 3) (a : RouteCase q j) (w : Funding q) (t : ℕ)
    (u : LateCount.Full.Alive.Prefix.Frame q j.val) : Prop where
  rank : LateCount.Full.Alive.Prefix.Core k (dummy a.1) (fun i => dummy (a.2.1 i)) a.2.2
    t u.state w.mask w.price
  seen : Recorded k (dummy a.1) (fun i => dummy (a.2.1 i)) a.2.2 t u.state
  hit : ∀ i, u.H i (dummy (a.2.1 i))
  stored : ∀ i ∉ busy k (dummy a.1) (fun b => dummy (a.2.1 b)) a.2.2 t,
    Stored k (dummy a.1) j.val (u.H i)
      (LateCount.Full.Alive.Prefix.observed k (dummy a.1) (fun b => dummy (a.2.1 b))
        a.2.2 t i) (w.fee i) (i ∈ recipients k a w)
  positive : ∀ i, 1 ≤ w.fee i
  budget : w.price * (∏ i, (w.fee i : ℚ)) ≤ u.factor

def initialFunding (q : ℕ) : Funding q := ⟨fun _ => 0,1,fun _ => 1,fun _ => none⟩

theorem fundedRoot (k : Fin 3) (o : Fin (Event.width k)) (S : Finset (Fin q))
    (x : Ticket) (y : Fin q → Ticket) (tr : Trace q j.val)
    (px : parentEvent k o x) (hy : Uniform2754.HighSource.history (ownerLane k (fixedOwner k o) S) y) :
    Funded (j:=j) k (x.1,fun i => (y i).1,tr) (initialFunding q) 0 (LateCount.Full.Alive.Prefix.Frame.first k o S) := by
  let X := dummy x.1
  let Y := fun i => dummy (y i).1
  have owner : Event.owner k X = o := px
  have matchS : LateCount.Full.Alive.Prefix.active k X Y tr 0 = S := by
    rw [LateCount.Full.Alive.Prefix.active_zero,owner,←fixed_eq k o]
    change matchSet k (fixedOwner k o) y = S
    rw [←ownerExact] at hy
    exact hy
  refine ⟨?_,signals_zero _ _ rfl _ _,?_,?_,fun _ => le_rfl,?_⟩
  · have h := core_start k X Y tr
    rw [matchS] at h
    exact h
  · intro i
    change ownerLane k (fixedOwner k o) S i (Y i)
    specialize hy i
    unfold ownerLane at hy ⊢
    split <;> split at hy <;> first | exact hy | contradiction
  · intro i hi
    change i ∉ busy k X Y tr 0 at hi
    simp only [busy,matchS,waiting_zero,union_empty] at hi
    change Stored k X j.val (ownerLane k (fixedOwner k o) S i)
      (LateCount.Full.Alive.Prefix.observed k X Y tr 0 i) 1 _
    rw [LateCount.Full.Alive.Prefix.observed,lastObs_zero]
    refine ⟨.virgin ?_,?_⟩
    · funext v
      simp only [ownerLane,if_neg hi,fixed_eq,owner]
    · intro v hv d rel
      exact False.elim (Nat.lt_irrefl _ rel.pos)
  · simp [initialFunding,LateCount.Full.Alive.Prefix.Frame.first]

#print axioms fundedRoot
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
