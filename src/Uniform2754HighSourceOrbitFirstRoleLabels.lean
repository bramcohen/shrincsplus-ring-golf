import Uniform2754HighSourceOrbitFirstRolePolicy
import Uniform2754OrdinaryHistoryProbePickCount
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 20000
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
variable {k : Fin 3} {r x : Ticket}

namespace AnyCut
variable {B : ℕ}
theorem regroup (t B h : ℕ) (S : Finset (Fin n)) (c : S.card=h)
    (V : ℕ → Fin n → ℚ) :
    plain t B S V = 1 + ∑ r∈Icc 2 h,subsetCost S (V r) r / discount B t ^ (r-1) := by
  have f : ∀ U∈pairs S,U.card∈Icc 2 h := by
    intro U m
    obtain ⟨s,l⟩ := mem_filter.mp m
    exact mem_Icc.mpr ⟨l,c ▸ card_le_card (mem_powerset.mp s)⟩
  rw [plain,←sum_fiberwise_of_maps_to f]
  congr 1
  refine sum_congr rfl fun r u => ?_
  have m := (mem_Icc.mp u).1
  have eq : (pairs S).filter (fun x => x.card=r) = S.powersetCard r := by
    ext x
    rw [pairs,mem_filter,mem_filter,mem_powerset,mem_powersetCard]
    grind
  rw [eq,subsetCost,sum_div]
  exact sum_congr rfl fun T b => by rw [(mem_powersetCard.mp b).2]

theorem marginal (r h : ℕ) (v : Fin n → ℚ) (hi : r≤h) :
    (∑ S∈(univ : Finset (Fin n)).powersetCard h,subsetCost S v r) =
    ((n-r).choose (h-r):ℚ) * subsetCost univ v r := by
  let all := (univ : Finset (Fin n)).powersetCard
  have eq (S : Finset (Fin n)) : subsetCost S v r =
      ∑ T∈all r, if T⊆S then ∏ i∈T,v i else 0 := by
    rw [←sum_filter]
    have e : (all r).filter (fun T => T⊆S) = S.powersetCard r := by ext T; simp [all,and_comm]
    rw [e];rfl
  simp_rw [eq]
  rw [sum_comm]
  conv_rhs => rw [←eq univ,subsetCost,mul_sum]
  apply sum_congr rfl
  intro T m
  have c := (mem_powersetCard.mp m).2
  rw [←sum_filter,sum_const,nsmul_eq_mul,card_filter_powersetCard_subset T univ h
    (subset_univ _) (by omega),card_univ,Fintype.card_fin,c]

def count (n h r : ℕ) := h.choose r * r.factorial * (n-r).descFactorial (h-r)

theorem countEq (n h r : ℕ) (l : r≤h) :
    count n h r = h.factorial * (n-r).choose (h-r) := by
  rw [count,Nat.descFactorial_eq_factorial_mul_choose,←mul_assoc,
    Nat.choose_mul_factorial_mul_factorial l]

def countPrice (t B h : ℕ) (V : ℕ → Fin n → ℚ) :=
  (n.descFactorial h:ℚ) +
    ∑ r∈Icc 2 h,(count n h r:ℚ) * subsetCost univ (V r) r / discount B t ^ (r-1)

theorem injectPrice (t B h : ℕ) (V : ℕ → Fin n → ℚ) :
    (∑ z : Fin h ↪ Fin n,plain t B (univ.image z) V) = countPrice t B h V := by
  rw [Seam.Assignment.unordered h (fun S => plain t B S V)]
  have a := fun S (q : S∈(univ : Finset (Fin n)).powersetCard h) =>
    regroup t B h S (mem_powersetCard.mp q).2 V
  rw [sum_congr rfl a,sum_add_distrib,mul_add,sum_const,nsmul_eq_mul,mul_one,
    card_powersetCard,card_univ,Fintype.card_fin,sum_comm,mul_sum,countPrice,
    Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  congr 1
  refine sum_congr rfl fun r m => ?_
  have l := (mem_Icc.mp m).2
  rw [←sum_div,marginal r h _ l,countEq n h r l,Nat.cast_mul]
  ring
#print axioms injectPrice
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
