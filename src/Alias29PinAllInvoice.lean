import Alias29PinAllNumbers
import Alias29PinAllCond
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open PhysicalRanks FastPairs Finset
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 8400
def invoice : ℕ → ℕ → ℕ
  | 0,0 => 0
  | 0,1 => 0
  | 0,2 => 37114784
  | 0,3 => 4209666811824
  | 0,4 => 74020914810300032
  | 1,0 => 2320
  | 1,1 => 141335108
  | 1,2 => 2333184107268
  | 1,3 => 25941706890394892
  | 2,0 => 78740632
  | 2,1 => 811814456340
  | 2,2 => 7106407847173684
  | 3,0 => 215389451032
  | 3,1 => 1646009310146444
  | 4,0 => 341024534783368
  | _,_ => 0
def merged (d m : ℕ) := (invoice d m:ℚ)/(1020:ℚ)^(1+d+m)
theorem mergedEq {d m : ℕ} (l : d+m ≤ 4) : (6:ℚ)^m * firstCond d m=merged d m := by
  rw [merged]
  have a : d≤4 := by omega
  have b : m≤4 := by omega
  interval_cases d <;> interval_cases m <;> try (exfalso; omega)
  · rw [firstFormula,first00];norm_num [invoice]
  · rw [firstFormula,first01];norm_num [invoice]
  · rw [firstFormula,first02];norm_num [invoice]
  · rw [firstFormula,first03];norm_num [invoice]
  · rw [firstFormula,all04];norm_num [invoice]
  · rw [firstFormula,first10];norm_num [invoice]
  · rw [firstFormula,first11];norm_num [invoice]
  · rw [firstFormula,first12];norm_num [invoice]
  · rw [firstFormula,first13];norm_num [invoice]
  · rw [firstFormula,first20];norm_num [invoice]
  · rw [firstFormula,first21];norm_num [invoice]
  · rw [firstFormula,first22];norm_num [invoice]
  · rw [firstFormula,first30];norm_num [invoice]
  · rw [firstFormula,first31];norm_num [invoice]
  · rw [firstFormula,all40];norm_num [invoice]
theorem mergedJoint {H : Type} [Fintype H] (e : H → Bool) (h : Fintype.card H ≤ 4) :
    (∏ j, if e j then (1:ℚ) else 6)*jointPrice e=merged (heads e) (edges e) := by
  rw [jointCond,splitType e (fun b => if b then 1 else 6)]
  simp only [↓reduceIte,Bool.false_eq_true,one_pow,one_mul]
  apply mergedEq
  rw [heads,edges,card_filter_add_card_filter_not,card_univ]
  exact h
#print axioms mergedJoint
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
