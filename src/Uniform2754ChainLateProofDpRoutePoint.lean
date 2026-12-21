import Uniform2754ChainLateProofDpDayFacts
import Uniform2754ChainLateProofDpWitnessPoint
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
namespace Ranked
variable {n j : ℕ} (k : Fin 3) {x : Ticket} {y : Bucket n}
variable {a : Schedule n j} {r : Fin n → ℕ}
open CensusDp

variable (p : Profile) (coarse : Bool) (e : Fin j) (b : Node n j)

variable (s : TurnSlice n) (d : Sample n j)

def lanePrice (i : Fin n) (t D : ℕ) :=
  laneRate (pointRate (Event.width k)) (addition (prior b (lowerDate j e.val) e.val) i)
    (prior b 0 e.val) t D i

def pointBound (i : Fin n) (t : ℕ) :=
  ∀ (z : Site) (D : ℕ), rangeCase D → distant ((Event.path k d.1).site t) z D →
    probability (atSite k (s.lane e.val b i) t z) / debitAt k d.1 d.2.1 d.2.2.1 t i ≤
      probability (s.lane e.val b i) * lanePrice k e b i t D

theorem route_point (hj : j < 44) (cell : withinCell e.val b.cell d)
    (u : Ranks (Fin n)) (w : witnesses k p d.1 d.2.1 d.2.2.1 d.2.2.2 u a)
    (desc : describes k coarse e.val b (rerank k d.1 u.2) (rerankBucket k d.2.1 u) a d.2.2.1)
    {t : ℕ} (ht : t ≤ j) {i : Fin n}
    (hit : i ∈ restart k (rerank k d.1 u.2) (rerankBucket k d.2.1 u) a t)
    (off : i ∉ occupied k (rerank k d.1 u.2) (rerankBucket k d.2.1 u) a e.val)
    (prev : previous d.2.2.1 i t = previous d.2.2.1 i e.val) :
    pointBound k e b s d i t := by
  have outside : i ∉ activeSet b := by
    rw [activeSet,desc.2.1,pair_set_eq desc.2.2.1]
    exact off
  intro z D dist far
  unfold lanePrice laneRate
  refine witness_point k p w hj ht hit z dist far _ ?_ _ ?_
  · intro virgin
    have unused := (of_decide_eq_true virgin).2
    rw [prior_eq k desc w.2.2.1 cell.2.1] at unused
    rw [prev,←w.2.2.1]
    exact unused_first unused
  · rw [slice_off _ _ _ _ outside,desc.2.2.2.2 i,prev,if_neg]
    rw [desc.2.1]
    exact off

theorem single_point (hj : j < 44) (mem : d ∈ sliceMembers k p coarse e b s)
    {i : Fin n} {c h : Bool} (pick : takesAt k p coarse e b (.single i c h) d) :
    pointBound k e b s d i e.val ∧ stableAt k e.val (s.lane e.val b i) := by
  obtain ⟨u,a,w,desc,route⟩ := pick
  have m : i ∈ fresh k (rerank k d.1 u.2) (rerankBucket k d.2.1 u) a e.val := by
    rw [route.1]; exact mem_singleton_self _
  exact ⟨route_point k p coarse e b s d hj (mem_filter.mp (mem_filter.mp mem).1).2.1
    u w desc e.isLt.le (mem_sdiff.mp m).1 (fresh_off m) rfl,
    (slice_stable k coarse e b s _ desc route).2.2 i (mem_singleton_self _)⟩

theorem duo_point (hj : j < 44) (mem : d ∈ sliceMembers k p coarse e b s)
    {q : Bool → Fin n} (pick : takesAt k p coarse e b (.duo q) d) :
    q false ≠ q true ∧ ∀ v, pointBound k e b s d (q v) (e.val+1) := by
  obtain ⟨u,a,w,desc,route⟩ := pick
  obtain ⟨ne,both⟩ := pairRestart w.2.1 e route.2
  refine ⟨ne,?_⟩
  intro v
  have hit := (both v).2
  refine route_point k p coarse e b s d hj (mem_filter.mp (mem_filter.mp mem).1).2.1
    u w desc e.isLt hit (next_off w.2.1 hit) ?_
  rw [←w.2.2.1]
  exact next_previous w.2.1 hit

#print axioms single_point
#print axioms duo_point
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
