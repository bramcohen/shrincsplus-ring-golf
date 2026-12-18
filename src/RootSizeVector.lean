import RootSizeOwner
namespace Short2755.Primary.RootSize
open Shared ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual RootBudget
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure
noncomputable section
set_option maxHeartbeats 7000000
set_option maxRecDepth 12000
variable (i : Fin 31) (b : Fin (load i) → Front) (j : Fin 512)
def square := (preMass i b j)^2 * RootSize.second (count i b j)
def factor := tilt (firstOwner i b j) (square i b j)
def rule : Rule := fun k v l x => factor k v l * x
theorem meanNN : 0 ≤ firstOwner i b j := (umean_nonneg (fun _ => groupNN _ _ _)).trans_eq (Cert.ownerFirst i b j)
theorem valid : Valid rule := by
  intro k v l x hx
  have hd := (repricing .equal).1
  have hm := meanNN k v l
  have hs : 0 ≤ square k v l := (umean_nonneg (fun a => sq_nonneg _)).trans (ownerSecond k v l)
  constructor
  · have pos {m s : ℚ} (ml : 0 ≤ m) (sl : 0 ≤ s) : 0 ≤ tilt m s := by
      unfold tilt
      split
      · exact zero_le_one
      · exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hd.le) ml) sl
    exact mul_nonneg (pos hm hs) hx
  · exact mul_le_of_le_one_left hx (admissible _ _ hm)
def line := factor i b j * firstOwner i b j
def ga := ∑ j, line i b j
def gb := (∑ j, (factor i b j)^2 * square i b j) + (ga i b)^2 - ∑ j, (line i b j)^2
def scaled := (∑ j, firstOwner i b j) - ga i b + best (ga i b) (gb i b)
def kept (a : (split i).A) := rule i b j (fundsAt (split i) b j a)
theorem avg : mu (kept i b) j = line i b j := by
  unfold mu kept line rule firstOwner
  rw [umean_mul_left,Cert.ownerFirst]
theorem sumAvg : first univ (kept i b) = ga i b := by simp only [first,avg,ga]
theorem vector : localCharge rule i ≤ umean (split i).B (scaled i) := by
  apply umean_mono
  intro b
  change Fin (load i) → Front at b
  change adjusted univ (fundsAt (split i) b) (kept i b) ≤ _
  have h : RootIndividual.second univ (kept i b) ≤ gb i b := by
    unfold RootIndividual.second gb
    simp only [sumAvg,avg]
    apply sub_le_sub _ le_rfl
    apply add_le_add _ le_rfl
    apply sum_le_sum
    intro j _
    simp only [kept,rule,mul_pow,umean_mul_left]
    exact mul_le_mul_of_nonneg_left (ownerSecond i b j) (sq_nonneg _)
  have hn : 0 ≤ RootIndividual.second univ (kept i b) :=
    (umean_nonneg (fun a => sq_nonneg _)).trans
      (second_le _ _ (fun j k ne => (Terminal.joint i b j k ne (rule i b j) (rule i b k)).le))
  have hm : 0 ≤ ga i b := by
    rw [←sumAvg]
    exact sum_nonneg fun j _ => umean_nonneg fun a => (valid i b j _ (groupNN _ _ _)).1
  have he : first univ (fundsAt (split i) b) = ∑ j, firstOwner i b j :=
    sum_congr rfl fun j _ => Cert.ownerFirst i b j
  unfold adjusted scaled
  rw [he,sumAvg]
  apply add_le_add le_rfl
  apply (minimizes hm hn (admissible _ (gb i b) hm)).trans
  have hd := (repricing .equal).1
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h (by positivity))
theorem window (w : Row) : Grid.Join.CoverageSplit.Ledger.total w price ≤
    ∑ i, Cells.weight w i * umean (split i).B (scaled i) :=
  (total_le w rule valid).trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (vector i) (Cells.nonneg w i))
#print axioms window
end
end Short2755.Primary.RootSize
