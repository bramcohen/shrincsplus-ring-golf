import Alias29ExternalWidePay
namespace Short2755.Primary.RootGame.Alias29.External.Wide
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census _root_.Alias29.Digest Batch
open ShrincsGolfCandidate.CodeW
open _root_.Short2755.Primary.Grid.Join.Measure
open _root_.Alias29.Digest (Answer)
open CellChoice.Build
open KeyTail
def lite (f : Failures) : Failures := { f with top := ∅ }
theorem lite_ok {f : Failures} (h : usable f) : usable (lite f) := ⟨h.1,h.2.1,h.2.2.1,by simp [lite]⟩

variable {f : Failures} (h : usable f) (t : Carry)
abbrev data := ofFailures f h
abbrev lowerData := ofFailures (lite f) (lite_ok h)
def miss (x : Answer) := check Search.bare t x && !(good (lowerData h) t x)
theorem nonTop (x : Answer) : good (lowerData h) t x =
    (check Search.bare t x && decide ((read x).1 ∉ f.leaf ∧ (read x).1.2 ∉ f.branch ∧
      (read x).1.2.2 ∉ f.suffix)) := by
  simp [good,lowerData,ofFailures,Census.keep,lite,not_or]
theorem lower_size :
    29*2826625351680 - (614407+512*145)*(29*36) - 12*(512*(29*4992*6)) ≤ size (lowerData h).s := by
  have z := _root_.Alias29.loss f.leaf f.branch f.suffix ∅ (Fintype.card_fin 512)
  have h1 := h.1
  have h2 := h.2.1
  have h3 := h.2.2.1
  rw [card_empty] at z
  have l : 29*2826625351680 - (614407+512*145)*(29*36) - 12*(512*(29*4992*6)) ≤
      _root_.Alias29.live f.leaf f.branch f.suffix ∅ := by omega
  rw [_root_.Alias29.live_eq] at l
  refine le_trans l (le_of_eq ?_)
  unfold size
  apply sum_congr rfl
  intro i _
  have iff : i ∈ (lowerData h).s ↔ ¬ (i ∈ f.leaf ∨ i.2 ∈ f.branch ∨ i.2.2 ∈ f.suffix ∨
      i.2.2.2 ∈ (∅ : Finset (Fin 412))) :=
    ⟨fun a => (mem_filter.mp a).2,fun b => mem_filter.mpr ⟨mem_univ _,b⟩⟩
  split
  next e => exact (if_neg (mt iff.mp (not_not.mpr e))).symm
  next e => exact (if_pos (iff.mpr e)).symm

def tilt := (1:ℚ)/8192
theorem advance : 1/120000 ≤ freq (data h) ∧
    odds Search.bare - freq (lowerData h) ≤ freq (data h) * tilt := by
  have min : 1/120000 ≤ freq (data h) := by
    unfold freq
    rw [Search.fullPrice]
    exact le_trans (by decide +kernel) (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (limits (data h)).1 (by decide +kernel)) (by decide +kernel))
  refine ⟨min,?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right min (by decide +kernel : 0 ≤ tilt))
  unfold freq
  rw [Search.fullPrice]
  exact le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (Nat.cast_le (α:=ℚ) |>.mpr (lower_size h)) (by decide +kernel))
    (by decide +kernel)) _) (by decide +kernel)

theorem missMean :
    umean Answer (fun x => if miss h t x then 1 else 0) =
    odds Search.bare - freq (lowerData h) := by
  refine Eq.trans (umean_congr (g:=fun x =>
    (if check Search.bare t x then (1:ℚ) else 0) + (-1)*(if good (lowerData h) t x then 1 else 0)) ?_) ?_
  · intro x
    cases e : check Search.bare t x <;> simp [miss,good,e] <;> split <;> norm_num
  rw [umean_add,umean_mul_left,External.unit,freq_eq]
  ring
#print axioms advance
#print axioms missMean
end
end Short2755.Primary.RootGame.Alias29.External.Wide

-- rss41004
