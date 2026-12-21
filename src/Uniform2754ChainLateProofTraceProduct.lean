import Uniform2754ChainLateProofTraceBudget
import Uniform2754ChainLateProofFactor

/-! A fixed history may test many helpers against the same rank word.
Average those tests jointly. Only the path factors separate over
helpers, and their product still depends on the common target. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Reentry.Paired.Forest Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover

variable {n j : ℕ} (k : Fin 3)

def groupedPrice (test : Ranks (Fin n) → ℚ) (lane : Ticket → Fin n → Ticket → ℚ)
    (x : Ticket) (b : Bucket n) :=
  (∏ i, lane x i (b i)) * test (oldRanks k x b)

def stableLane (lane : Ticket → Fin n → Ticket → ℚ) :=
  ∀ x i y u v, lane (rerank k x u) i (rerank k y v) = lane x i y

theorem meanRight {A : Type} [Fintype A] (f : A → ℚ) (c : ℚ) :
    avg (fun a => f a * c) = avg f * c := by
  unfold avg
  rw [←sum_mul,div_mul_eq_mul_div]

theorem groupedMean (test : Ranks (Fin n) → ℚ) (lane : Ticket → Fin n → Ticket → ℚ)
    (stable : stableLane k lane) :
    avg (fun x => avg (groupedPrice k test lane x)) =
      avg (fun x => ∏ i, avg (lane x i)) * avg test := by
  have e (x : Ticket) (b : Bucket n) (z : Ranks (Fin n)) :
      groupedPrice k test lane (rerank k x z.2) (rerankBucket k b z) =
        (∏ i, lane x i (b i)) * test z := by
    have back : oldRanks k (rerank k x z.2) (rerankBucket k b z) = z :=
      congrArg (fun a : Samples n => a.2.2) (exchangeTwice k (x,b,z))
    rw [groupedPrice,back]
    unfold stableLane at stable
    simp only [rerankBucket,stable]
  rw [averageRanks k (groupedPrice k test lane)]
  simp_rw [e,avgTimes,meanRight,productMean]

theorem groupedBudget {I : Type} (hn : 0 < n) (hj : j < 44) {p : Profile}
    (hp : p ∈ grid n) (S : Finset I) (project : I → Trace n j)
    (test : I → Ranks (Fin n) → ℚ) (lane : I → Ticket → Fin n → Ticket → ℚ)
    (tn : ∀ t ∈ S, ∀ z, 0 ≤ test t z)
    (ln : ∀ t ∈ S, ∀ x i y, 0 ≤ lane t x i y)
    (stable : ∀ t ∈ S, stableLane k (lane t))
    (cover : ∀ x b z s, realizes k x b p z s →
      ∃ t ∈ S, project t = z ∧ affordable k x b j (finish z)
        (groupedPrice k (test t) (lane t) x b)) :
    mass (book k hn hj) p ≤ Load.unitCap k *
      ∑ t ∈ S, avg (fun x => ∏ i, avg (lane t x i)) * avg (test t) := by
  refine refineMass k hn hj hp S project (fun t => groupedPrice k (test t) (lane t))
    (fun t => avg (fun x => ∏ i, avg (lane t x i)) * avg (test t)) ?_ cover ?_
  · intro t ht x b
    exact mul_nonneg (prod_nonneg fun i _ => ln t ht x i (b i)) (tn t ht _)
  · intro t ht
    exact (groupedMean k _ _ (stable t ht)).le

#print axioms groupedBudget
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
