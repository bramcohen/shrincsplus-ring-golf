import Uniform2754ChainOrderedProofNativeGroup
import Uniform2754ChainLateProofReserve

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000

open Reentry.Uniform2754.HighSource.LateCount.Full
open Reentry.Uniform2754.HighSource.Return.OrbitBill
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
namespace Census
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

open Reentry.Uniform2754.HighSource
open Reentry.Paired Reentry.Paired.Forest

open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest (LivePacket atTime free live)
variable {A : Fin n → Finset (Core k)} {w : Path} {M : Fin n → ℚ}
   {g : Fin n → Paired.Status} {d : Fin n → ℤ} {inner : Fin n}
   (packet : LivePacket k A w j M g d inner) (hj : j<44)
   (pre : Paired.Forest.Prefix (j+1) w (Event.path k x))
def packetRate (k : Fin 3) (j : ℕ) (a : Offer) : ℚ :=
  let r : ℚ := match a.1 with
    | .pending => 1
    | .centered => 2
    | .released .. => dated (j+1) (atTime (j+1) a.1) (a.2 : ℤ)
  r * (degreeScale k.val (j+1) / 2048)

theorem packetUnit (i : Fin n) :
    (packet.population hj pre).unit i = packetRate k j (g i, distance (g i) (d i)) := by
  let v := packet.population hj pre
  have U : i ∈ v.U ↔ g i=.pending := by change i ∈ free g ↔ _; simp [free]
  have C : i ∈ v.C ↔ g i=.centered := by change i ∈ live g ↔ _; simp [live]
  have D : v.d i=d i := rfl
  have T : v.r i=atTime (j+1) (g i) := rfl
  change v.unit i=_
  have absD : (|d i|).natAbs = (d i).natAbs := by rw [←Int.natCast_natAbs,Int.natAbs_natCast]
  cases e : g i <;>
    simp [Population.unit,Population.base,datedRate,packetRate,U,C,T,D,e,distance,dated,priorFee]
  exact Or.inl (by rw [absD])

variable {K : Type} [DecidableEq K]
def packetPeak (k : Fin 3) (j : ℕ) (tag : Paired.Status → K) (r : K) : ℚ :=
  let S := ((menuAt j).filter fun a : Offer => tag a.1 = r).image
    (fun a => packetRate k j a / charge a)
  (insert 0 S).max' (insert_nonempty ..)

theorem peakUnit (tag : Paired.Status → K) (i : Fin n) :
    (packet.population hj pre).unit i ≤
      charge (g i,distance (g i) (d i)) * packetPeak k j tag (tag (g i)) := by
  rw [packetUnit, mul_comm]
  have hp : 0 < charge (g i,distance (g i) (d i)) := Nat.cast_pos.mpr (feasible packet i).2
  apply (div_le_iff₀ hp).mp
  unfold packetPeak
  apply Finset.le_max'
  apply mem_insert_of_mem
  exact mem_image.mpr ⟨_,mem_filter.mpr ⟨(feasible packet i).1,rfl⟩,rfl⟩
#print axioms peakUnit
end Census
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000

open Reentry.Uniform2754.HighSource.LateCount.Full
open Reentry.Uniform2754.HighSource.Return.OrbitBill
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
namespace Census
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

open Reentry.Uniform2754.HighSource
open Reentry.Paired Reentry.Paired.Forest

open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest (LivePacket atTime free live)
variable {A : Fin n → Finset (Core k)} {w : Path} {M : Fin n → ℚ}
   {g : Fin n → Paired.Status} {d : Fin n → ℤ} {inner : Fin n}
   (packet : LivePacket k A w j M g d inner) (hj : j<44)
   (pre : Paired.Forest.Prefix (j+1) w (Event.path k x))
variable {K : Type} [DecidableEq K]
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest (onCore)
def packetQuote (k : Fin 3) (j : ℕ) (tag : Paired.Status → K)
    (f : Fin n → Paired.Status) (r : ℕ) :=
  2 * orderedCost univ (fun i => packetPeak k j tag (tag (f i))) r

theorem packetMoment (tag : Paired.Status → K) (r : ℕ) :
    (packet.population hj pre).price r ≤
      probability (Reentry.Uniform2754.HighSource.history (onCore k ∘ A)) *
        (∏ i, (Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.credit (g i) : ℚ)) * packetQuote k j tag g r := by
  let v := packet.population hj pre
  let fee := fun i => (Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.credit (g i) : ℚ)
  let u := fun i => packetPeak k j tag (tag (g i))
  have one (i : Fin n) : 1 ≤ fee i := by
    unfold fee
    exact_mod_cast (show 1 ≤ Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.credit (g i) from (feasible packet i).2)
  have un (i : Fin n) : 0 ≤ u i := by
    unfold u packetPeak
    apply Finset.le_max'
    exact mem_insert_self ..
  have le (i : Fin n) : v.unit i ≤ fee i * u i := peakUnit packet hj pre tag i
  have comp : orderedCost univ v.unit r ≤ (∏ a, fee a) * orderedCost univ u r := by
    unfold orderedCost subsetCost
    rw [mul_left_comm (∏ a, fee a)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [mul_sum]
    refine sum_le_sum fun t _ => ?_
    refine (prod_le_prod (fun a _ => v.rateNN a) (fun a _ => le a)).trans ?_
    rw [prod_mul_distrib]
    exact mul_le_mul_of_nonneg_right
      (prod_le_prod_of_subset_of_one_le (subset_univ _) (fun a _ => zero_le_one.trans (one a))
        (fun a _ _ => one a)) (prod_nonneg fun a _ => un a)
  change v.price r ≤ probability (Reentry.Uniform2754.HighSource.history v.H) *
    (∏ a, fee a) * (2 * orderedCost univ u r)
  unfold Population.price
  refine (mul_le_mul_of_nonneg_left comp (mul_nonneg (probNN _) (by norm_num))).trans_eq ?_
  ring
#print axioms packetMoment
end Census
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000

open Reentry.Uniform2754.HighSource.LateCount.Full
open Reentry.Uniform2754.HighSource.Return.OrbitBill
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
namespace Census
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

open Reentry.Uniform2754.HighSource
namespace PolynomialPrice
def step (a : ℚ) (v : ℕ → ℚ) (r : ℕ) :=
  v r + r * a * v (r-1)
instance : LeftCommutative step where
  left_comm a b v := by
    funext r
    unfold step
    ring
def coefficients (s : Multiset ℚ) :=
  s.foldr step (fun d => if d = 0 then 1 else 0)
theorem compiled {α : Type} [DecidableEq α] (s : Finset α) (p : α → ℚ) (r : ℕ) :
    orderedCost s p r = coefficients (s.val.map p) r := by
  induction s using Finset.induction_on generalizing r with
  | empty =>
    cases r with
    | zero => simp [orderedCost,subsetCost,coefficients]
    | succ r =>
      unfold orderedCost subsetCost
      rw [powersetCard_eq_empty.mpr (by simp)]
      simp [coefficients]
  | @insert a s ha ih =>
    have e : (insert a s).val.map p = p a ::ₘ s.val.map p := by
      rw [Finset.insert_val_of_notMem ha,Multiset.map_cons]
    rw [e,coefficients,Multiset.foldr_cons]
    change _ = step (p a) (coefficients (s.val.map p)) r
    cases r with
    | zero => simp [step,←ih,orderedCost,subsetCost]
    | succ r =>
      rw [markerUpdate s p ha,step,Nat.succ_sub_one,ih,ih]
      push_cast
      ring
variable {K : Type} [DecidableEq K]
def quote (k : Fin 3) (j : ℕ) (tag : Reentry.Paired.Status → K)
    (r : ℕ) (S : Multiset K) :=
  2 * coefficients (S.map (packetPeak k j tag)) r
theorem viaGroups (k : Fin 3) (j : ℕ) (tag : Reentry.Paired.Status → K)
    (f : Fin n → Reentry.Paired.Status) (r : ℕ) :
    packetQuote k j tag f r = quote k j tag r (groups tag f) := by
  rw [packetQuote,compiled,quote,groups,Multiset.map_map]
  rfl
#print axioms viaGroups
end PolynomialPrice
end Census
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
