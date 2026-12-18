import Alias29PinAllNumbers4
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Cover PhysicalRanks Finset Paired
open scoped Classical
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 8200
variable {H : Type} [Fintype H] [DecidableEq H] {w : Path} {g : H → Status} {R : Ranks H}
open Paths
variable (k j : ℕ) (b : Fin 11)
theorem dotEq4 (d : ℕ) (F : ℕ → ℚ) :
    total4 k j b d F =
      ∑ m ∈ univ.filter (fun m => degree4 m=d),∑ u ∈ range (k+1),∑ v ∈ range (j+1),
        moment8 k j u v b m * F (u+v) := by
  rw [readEq4]
  simp only [Fintype.sum_prod_type]
  rw [sum_comm,sum_div]
  conv_rhs => rw [sum_filter]
  apply sum_congr rfl
  intro m _
  by_cases e : degree4 m=d
  · simp only [coeff4,e,if_true,index4]
    rw [sum_comm,sum_div,← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro u _
    rw [sum_comm,sum_div,← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro v _
    rw [sampleEq4 _ _ _ _ _ _ (by omega) (by omega),←sum_mul,div_mul_eq_mul_div]
  simp [coeff4,e]
theorem maxDegree4 (m : Masks.Mask) : degree4 m < 5 := by
  have h : degree4 m ≤ Fintype.card (Fin 4) := card_le_univ _
  simp at h;omega
def sum4 (k j : ℕ) (b : Fin 11) (F : ℕ → ℕ → ℚ) :=
  ∑ d ∈ range 5,total4 k j b d (F d)
theorem sumEq4 (F : ℕ → ℕ → ℚ) :
    sum4 k j b F =
      ∑ m : Masks.Mask,∑ u ∈ range (k+1),∑ v ∈ range (j+1),
        moment8 k j u v b m * F (degree4 m) (u+v) := by
  have h : ∀ m ∈ univ,degree4 m ∈ range 5 := fun m _ => mem_range.mpr (maxDegree4 m)
  rw [sum4,←sum_fiberwise_of_maps_to h]
  apply sum_congr rfl
  intro d _
  rw [dotEq4]
  apply sum_congr rfl
  intro m hm
  rw [(mem_filter.mp hm).2]
#print axioms sumEq4

def backPrice4 (z i l : ℕ) :=
  ∑ j ∈ range (l+1),(l.choose j:ℚ)*sum4 i j 10
    (fun d a => terminalPrice8 (z+d) a (l-j))
theorem backPriceEq4 (z i l : ℕ) :
    backPrice4 z i l = ∑ n : Masks.Mask,back8 (z+degree4 n) i l n := by
  unfold backPrice4 back8
  rw [sum_comm (s:=univ)]
  simp only [sumEq4,mul_sum,mul_assoc]
def fullPrice4 (k h : ℕ) :=
  ∑ j ∈ range (h+1),(h.choose j:ℚ)*sum4 k j 9
    (fun d a => backPrice4 d a (h-j))
theorem fullPriceEq4 (h : ℕ) : fullPrice4 k h = table8 k h := by
  unfold table8 mix8
  conv_rhs =>
    arg 2;ext m
    rw [sum_comm]
    arg 2;ext j
    rw [sum_comm]
    arg 2;ext u
    rw [sum_comm]
  conv_rhs => rw [sum_comm]
  simp only [fullPrice4,sumEq4,backPriceEq4,mul_sum,mul_assoc]
#print axioms fullPriceEq4
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
