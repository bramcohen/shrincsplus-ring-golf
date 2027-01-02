import Uniform2754ChainLateProofDpCharge
import Uniform2754ChainLateProofDpSiteTurn
import Uniform2754ChainLateProofDpDirectResult
import Uniform2754ChainLateProofDpBox
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
section
namespace StopCover
namespace Ranked
variable {n j : ℕ} (k : Fin 3) (p : Profile)
open CensusDp
set_option maxRecDepth 6000

variable (X : Ticket → Prop) (Y : Fin n → Ticket → Prop)

theorem box_replace (i : Fin n) (H : Ticket → Prop) (d r : ℚ)
    (h : probability H / d ≤ probability (Y i) * r) :
    boxMass X (Function.update Y i H) / d ≤ boxMass X Y * r := by
  have rest : (∏ l ∈ univ.erase i, probability (Function.update Y i H l)) =
      ∏ l ∈ univ.erase i, probability (Y l) := by
    apply prod_congr rfl
    intro l m
    rw [Function.update_of_ne (mem_erase.mp m).1]
  unfold boxMass
  rw [←mul_prod_erase _ _ (mem_univ i),rest,Function.update_self,
    ←mul_prod_erase univ (fun l => probability (Y l)) (mem_univ i)]
  have nn : 0 ≤ probability X * ∏ l ∈ univ.erase i, probability (Y l) :=
    mul_nonneg (probNN _) (prod_nonneg fun _ _ => probNN _)
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left h nn).trans_eq ?_) <;> ring

theorem box_replace_two (i q : Fin n) (ne : i ≠ q) (H G : Ticket → Prop)
    (d e r s : ℚ) (pd : 0 ≤ d) (ns : 0 ≤ s)
    (hi : probability H / d ≤ probability (Y i) * r)
    (hq : probability G / e ≤ probability (Y q) * s) :
    boxMass X (Function.update (Function.update Y i H) q G) / (d*e) ≤ boxMass X Y * (r*s) := by
  have a := box_replace X Y i H d r hi
  have b := box_replace X (Function.update Y i H) q G e s (by
    rw [Function.update_of_ne ne.symm]; exact hq)
  rw [show ∀ x : ℚ, x / (d*e) = x / e / d from fun x => by ring]
  refine (div_le_div_of_nonneg_right b pd).trans ?_
  rw [mul_div_right_comm,←mul_assoc]
  exact mul_le_mul_of_nonneg_right a ns

#print axioms box_replace_two
end Ranked
end StopCover
end

section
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

namespace StopCover
namespace Ranked
variable {n j : ℕ} {k : Fin 3} {x : Ticket} {y : Bucket n}
variable {a : Schedule n j} {r : Fin n → ℕ}
open CensusDp

theorem restrict_hit {d : Fin j} {act : Action n} (plan : admissibleStops k x y a r)
    (route : takes k x y a d act) (Y : Fin n → Ticket → Prop) (mem : ∀ i, Y i (y i)) :
    ∀ i, act.restrict k Y d.val ((Event.path k x).site d.val) (Event.turn x d.val) i (y i) := by
  intro i
  have obs := plan.1 d
  cases act with
  | idle => exact mem _
  | single l center hit =>
    rw [route.2.1,positiveAt] at obs
    rw [Action.restrict]
    by_cases e : i = l
    · subst i
      rw [Function.update_self]
      obtain ⟨pos,turn⟩ := direct_direction obs.1 center route.2.2
      exact ⟨⟨mem _,pos⟩,turn⟩
    · rw [Function.update_of_ne e]
      exact mem _
  | duo q =>
    rw [route.2,positiveAt] at obs
    let c := Event.turn x d.val
    have both (b : Bool) : duoLane k Y d.val ((Event.path k x).site d.val) c q b (y (q b)) :=
      ⟨mem _,pairFixed (obs b).1 (obs b).2⟩
    rw [Action.restrict]
    by_cases e : i = q (!c)
    · subst i
      rw [Function.update_self]
      exact both _
    rw [Function.update_of_ne e]
    by_cases u : i = q c
    · subst i
      rw [Function.update_self]
      exact both _
    rw [Function.update_of_ne u]
    exact mem _

theorem restrict_ticket {d : Fin j} {act : Action n} (hj : j < 44) (u : Ranks (Fin n))
    (plan : admissibleStops k (rerank k x u.2) (rerankBucket k y u) a r)
    (route : takes k (rerank k x u.2) (rerankBucket k y u) a d act)
    (Y : Fin n → Ticket → Prop) (mem : ∀ i, Y i (y i))
    (all : ∀ i, stableAt k (d.val+1) (Y i))
    (fresh : ∀ i ∈ act.newLanes, stableAt k d.val (Y i)) :
    ∀ i, act.restrict k Y d.val ((Event.path k x).site d.val) (Event.turn x d.val) i (y i) := by
  have hi := d.isLt
  have pref (i : Fin n) : pathPrefix k (y i) (d.val+1) (rerankBucket k y u i) :=
    fun l hl => swapSite k (y i) (fun b => u.1 b i) l (by omega)
  have h := restrict_hit plan route Y (fun i => all i _ _ (mem i) (pref i))
  rw [swapSite k x u.2 d.val (by omega),swap_turn k x u.2 d.val (by omega)] at h
  intro i
  exact restrict_stable k Y _ _ _ act all fresh i _ _ (h i) (fun l hl => (pref i l hl).symm)

#print axioms restrict_hit
#print axioms restrict_ticket
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
