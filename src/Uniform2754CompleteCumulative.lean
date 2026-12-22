import Uniform2754CompleteQuiet
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
namespace Coins.Account.CarrierFinite
open Colors Rolling CarrierSupply CarrierAccept PhysicalRanks Wide.Repair.Hybrid
variable {n g q f d : ℕ} {M : Policies} {z : Lanes n} {p : Census} {σ : CarrierAccept.Shape}

def above (D : Finset (Fin 4)) := masks.filter fun m => D ⊆ m.toFinset

theorem maskSum (D : Finset (Fin 4)) (m : Mask) (hm : m ∈ masks) :
    ∑ v ∈ above D, Contacts.Masks.ind (v=m) = Contacts.Masks.ind (D ⊆ m.toFinset) := by
  by_cases h : D ⊆ m.toFinset
  · have u : m ∈ above D := mem_filter.mpr ⟨hm,h⟩
    rw [sum_eq_single_of_mem m u]
    · simp [Contacts.Masks.ind,h]
    intro b _ ne
    simp [Contacts.Masks.ind,ne]
  rw [Contacts.Masks.ind,if_neg h]
  refine sum_eq_zero fun b hb => ?_
  have ne : b ≠ m := fun e => h (e ▸ (mem_filter.mp hb).2)
  simp [Contacts.Masks.ind,ne]

theorem cumulative (j : Fin 11) (D : Finset (Fin 4)) (R : Fin n → Run) :
    (∑ m ∈ above D, avg (fun y : Paired.Row (Fin n) j =>
      Contacts.Masks.ind (m = holesRow j R y))) =
        avg (fun y => ∏ i, quietRate j D y (R i)) := by
  rw [← quietRate_eq]
  unfold avg
  rw [← sum_div,sum_comm]
  congr 1
  refine sum_congr rfl fun y _ => maskSum D _ ?_
  exact List.mem_toFinset.mpr (List.mem_sublists.mpr List.filter_sublist)

def quietPart (j : Fin 11) (D : Finset (Fin 4)) (y : RankDraw j) (r : Run) :=
  quietRate j D y r * runPart r

theorem darkPart (j : Fin 11) (D : Finset (Fin 4)) (y : RankDraw j) :
    quietPart j D y .dark = 1 := by
  have : Nonempty (RankDraw j) := ⟨⟨0,(Paths.limits _).1⟩⟩
  simp [quietPart,quietRate,quiet,Contacts.Masks.ind,runPart,avgConst]

theorem cumulativeRanks (d : ℕ) (h : d/4 < 11) (D : Finset (Fin 4)) (R : Fin n → Run) :
    (∑ m ∈ above D, (Colors.Body.mk R m []).ranks d) =
      avg (fun y => ∏ i, quietPart ⟨d/4,h⟩ D y (R i)) := by
  simp only [Colors.Body.ranks,Leg.rankMass,dif_pos h,Colors.Body.demo,Colors.Body.build,
    ← sum_mul,cumulative,quietPart,prod_mul_distrib]
  unfold avg
  rw [← sum_mul,div_mul_eq_mul_div]

#print axioms cumulativeRanks

end Coins.Account.CarrierFinite
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
