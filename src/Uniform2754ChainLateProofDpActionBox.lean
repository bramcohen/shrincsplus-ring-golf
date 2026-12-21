import Uniform2754ChainLateProofDpCharge
import Uniform2754ChainLateProofDpSiteTurn
import Uniform2754ChainLateProofDpDirectResult
import Uniform2754ChainLateProofDpReplace
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
namespace Ranked
variable {n j : ℕ} {k : Fin 3} {x : Ticket} {y : Bucket n}
variable {a : Schedule n j} {r : Fin n → ℕ}
open CensusDp

variable (k : Fin 3) (Y : Fin n → Ticket → Prop) (t : ℕ) (s : Site) (c : Bool)

def singleLane (i : Fin n) (center hit : Bool) :=
  fixedTurn (atSite k (Y i) t (directPoint s c center)) t (directLaneTurn c center hit)

def duoLane (q : Bool → Fin n) (b : Bool) :=
  atSite k (Y (q b)) (t+1) (alternate (Alias29.step s (!c)) b)

def Action.restrict : Action n → Fin n → Ticket → Prop
  | .idle => Y
  | .single i center hit => Function.update Y i (singleLane k Y t s c i center hit)
  | .duo q => Function.update (Function.update Y (q c) (duoLane k Y t s c q c))
      (q (!c)) (duoLane k Y t s c q (!c))

theorem restrict_stable (act : Action n) (all : ∀ i, stableAt k (t+1) (Y i))
    (fresh : ∀ i ∈ act.newLanes, stableAt k t (Y i)) :
    ∀ i, stableAt k (t+1) (act.restrict k Y t s c i) := by
  intro i
  cases act with
  | idle => exact all _
  | single l b u =>
    rw [Action.restrict]
    by_cases e : i = l
    · subst i
      rw [Function.update_self]
      exact stable_turn k (stable_site k (fresh l (mem_singleton_self _)) _) _
    · rw [Function.update_of_ne e]; exact all _
  | duo q =>
    rw [Action.restrict]
    by_cases e : i = q (!c)
    · subst i
      rw [Function.update_self]
      exact stable_site k (all _) _
    rw [Function.update_of_ne e]
    by_cases e' : i = q c
    · subst i
      rw [Function.update_self]
      exact stable_site k (all _) _
    rw [Function.update_of_ne e']
    exact all _

theorem restrict_other (act : Action n) (i : Fin n) (off : i ∉ act.started) :
    act.restrict k Y t s c i = Y i := by
  cases act with
  | idle => rfl
  | single l b u =>
    have ne : i ≠ l := fun e => off (mem_union.mpr (.inl (mem_singleton.mpr e)))
    exact Function.update_of_ne ne _ _
  | duo q =>
    have ne (b : Bool) : i ≠ q b := fun e => off (mem_union.mpr (.inr
      (mem_filter.mpr ⟨mem_univ _,q,rfl,b,e.symm⟩)))
    rw [Action.restrict,Function.update_of_ne (ne _),Function.update_of_ne (ne _)]

#print axioms restrict_stable
#print axioms restrict_other
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
