import Uniform2754LateSurvivalCensusPattern
import Uniform2754LatePrefixTrace

/-!
Charge only patterns whose generating histories contain the sampled bucket.
Regions can overlap. On one bucket, equality of patterns implies equality
of regions, so one trace per such pattern suffices.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

variable {A : Type}

def Covers (k : Fin 3) (j : ℕ) (p : Profile) (s : Finset A)
    (q : A → RouteQuote (Fin n) (Pat n)) : Prop :=
  ∀ (x : Ticket) (y b : Bucket n) (v : Population k n j x),
    generated v b → history v.H y → (patOf v).label j = p →
      ∃ a ∈ s, (q a x.1 (fun i => (y i).1)).label = patOf v ∧
        (patOf v).cost ≤ (q a x.1 (fun i => (y i).1)).pay x y

theorem bucketSum (k : Fin 3) (hn : 0 < n) (hj : j < 44) (x : Ticket)
    (F : Finset (Region n)) :
    ∑ H ∈ F, regionWeight k hn hj x H =
      avg (fun y : Bucket n => ∑ H ∈ F.filter (fun H => H y),
        (regionPat k hn hj x H).cost) := by
  simp_rw [sum_filter, avgFinset]
  apply sum_congr rfl
  intro H _
  rw [regionWeight_eq, ←patOf_cost, mul_comm]
  change (regionPat k hn hj x H).cost * avg (fun y => Masks.ind (H y)) = _
  rw [←avgTimes]
  apply congrArg avg
  funext y
  by_cases h : H y <;> simp [Masks.ind, h]

theorem Covers.census_le {p : Profile} {s : Finset A}
    {q : A → RouteQuote (Fin n) (Pat n)} (h : Covers k j p s q)
    (hn : 0 < n) (hj : j < 44)
    (nn : ∀ a ∈ s, ∀ r u, 0 ≤ (q a r u).fee) :
    census k hn hj p ≤ Load.unitCap k * traceTotal s q := by
  unfold census
  apply mul_le_mul_of_nonneg_left _ (Load.capPos _)
  rw [←traceAverage]
  apply avgMono
  intro x
  rw [bucketSum]
  apply avgMono
  intro y
  apply traceBound _ s (regionPat k hn hj x) (fun a => (q a x.1 (fun i => (y i).1)).label)
  · intro H m H' m' eq
    obtain ⟨m,hy⟩ := mem_filter.mp m
    obtain ⟨m',hy'⟩ := mem_filter.mp m'
    exact region_eq k hn hj x (mem_filter.mp m).1 (mem_filter.mp m').1 eq hy hy'
  · intro a ma
    apply mul_nonneg (nn a ma _ _)
    unfold Masks.ind
    split <;> norm_num
  · intro H m
    obtain ⟨m,hy⟩ := mem_filter.mp m
    obtain ⟨mr,lab⟩ := mem_filter.mp m
    obtain ⟨b,_,g⟩ := builtFrom k hn hj x mr
    rw [regionLabel_pat] at lab
    exact h x y b _ g (by rw [(represents k hn hj x mr).1]; exact hy) lab

#print axioms bucketSum
#print axioms Covers.census_le
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
