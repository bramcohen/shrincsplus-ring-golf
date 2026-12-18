import Uniform2754ChainRepairWindow36
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Plan
variable {q z j m : ℕ} {p : ℚ} {i : Fin 63} {y : ℤ} {xs : Demand n} {s : Finset Spot}
variable (d : Plan n k r j i y xs)
def mass (s : Finset Spot) := ∑ a : ↥s ↪ Fin n,d.baseMass a
theorem basic (lo : 29≤n) (hi : n≤73) (sub : s⊆slotsHere d.w.width d.w.depth)
    (path : Route n (j+1) 44 p) :
    avg (fun x => probability (d.permit s x)) ≤ d.mass s * p := by
  refine (d.policy lo hi sub (.basic p path)).trans ?_
  change probability d.target * p * _ ≤ _
  have main : charge d.frame k (j+12) d.w.width (history (markedHistory d.A xs k r j)) univ s ≤
      ∑ a : ↥s ↪ Fin n, probability (history (d.helpers a)) := by
    refine bucketUnion _ _ (fun a => history (d.helpers a)) _ ?_ (fun _ _ => le_rfl)
    rintro b ⟨h,a,e⟩
    refine ⟨a,mem_univ _,?_⟩
    intro z
    refine ⟨h z,?_⟩
    intro t ht
    obtain ⟨u,rfl,rfl⟩ := (scheduleIff a z t).mp ht
    exact (e u).2
  refine (mul_le_mul_of_nonneg_left main (mul_nonneg (probNN _) (pathNN path))).trans (le_of_eq ?_)
  rw [mass,mul_sum,sum_mul]
  refine sum_congr rfl fun a _ => ?_
  unfold baseMass
  ring

def importance (c : ℚ) (s : Finset Spot) :=
  factor c d.w.width d.w.depth s * d.mass s

theorem massNN (s : Finset Spot) : 0≤d.mass s :=
  sum_nonneg (fun _ _ => mul_nonneg (probNN _) (probNN _))

theorem importanceNN {c : ℚ} (h : 1≤c) (s : Finset Spot) : 0≤d.importance c s :=
  mul_nonneg (factorNN h _ _ _) (d.massNN _)

def terms (c : ℚ) (V : ℕ → ℚ) (b : ℕ) :=
  ∑ s∈(slotsHere d.w.width d.w.depth).powerset,
    d.importance c s * subsetCost s (fun z => V z.1) b

def summed (c : ℚ) (t B h : ℕ) (Z : Scale) :=
  (n.descFactorial h:ℚ)*d.terms c (fun _ => 1) 0 +
    ∑ b∈Icc 2 h,(count n h b:ℚ) * d.terms c (Z.V b) b / discount B t ^ (b-1)

theorem zeroTerm (c : ℚ) : d.terms c (fun _ => 1) 0 =
    ∑ s∈(slotsHere d.w.width d.w.depth).powerset,d.importance c s := by
  simp [terms,subsetCost]

theorem moments (c : ℚ) (t B h : ℕ) (Z : Scale) :
    (∑ s∈(slotsHere d.w.width d.w.depth).powerset,
      d.importance c s * priceLabels n t B h Z s) = d.summed c t B h Z := by
  unfold summed priceLabels
  rw [d.zeroTerm,mul_sum]
  simp only [mul_add,mul_sum,sum_add_distrib]
  congr 1
  · exact sum_congr rfl fun _ _ => mul_comm _ _
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [terms,mul_sum,sum_div]
  refine sum_congr rfl fun s _ => ?_
  ring

def costSum (c : ℚ) (t B m : ℕ) (p : ℚ) (Z : Scale) (C : ℕ → ℚ) :=
  ∑ h∈range (n+1),C h * (price p B m * base t B ^ h) * d.summed c t B h Z

theorem regrouped (c : ℚ) (t B m : ℕ) (p : ℚ) (Z : Scale) (C : ℕ → ℚ) :
    (∑ s∈(slotsHere d.w.width d.w.depth).powerset,
      d.importance c s * totalCensus n t B m p Z s C) = d.costSum c t B m p Z C := by
  unfold totalCensus costSum
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  rw [←d.moments,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

def weight (c : ℚ) :=
  c^(need n (j+12) d.w.depth d.w.width)*avg (fun x => probability (d.beginAt x))

theorem window {c : ℚ} (h : 1≤c) (C : Finset Spot → ℚ)
    (e : ∀ s,s⊆slotsHere d.w.width d.w.depth →
      avg (fun x => probability (d.permit s x)) ≤ d.mass s * C s) :
    d.weight c ≤ ∑ s∈(slotsHere d.w.width d.w.depth).powerset, d.importance c s * C s := by
  refine (windowBill (xs:=xs) (y:=y) (r:=r) (k:=k) h d.w d.beginAt
    (fun _ _ t => t.2.2)).trans ?_
  refine sum_le_sum fun s a => ?_
  rw [importance,mul_assoc]
  exact mul_le_mul_of_nonneg_left (e _ (mem_powerset.mp a)) (factorNN h _ _ _)

theorem firstPrice {c : ℚ} (h : 1≤c) (lo : 29≤n) (hi : n≤73) (path : Route n (j+1) 44 p) :
    d.weight c ≤ p*d.terms c (fun _ => 1) 0 := by
  refine (d.window h (fun _ => p) (fun _ s => d.basic lo hi s path)).trans (le_of_eq ?_)
  rw [d.zeroTerm,←sum_mul,mul_comm]
#print axioms firstPrice
#print axioms regrouped
end Plan
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

