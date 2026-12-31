import Uniform2753CountScreen
namespace Uniform2753.CountScreen
open Finset
def span : ℕ := 1200
namespace Row
variable (r : Row)
def words := (box r.widths).filter fun d => (∑ i, d i) = r.target
def reachable := covered r.front r.back r.rules
def admissible := r.reachable.filter fun d => (∑ i, d i) = r.target
def selected := r.reachable.filter fun d => (∑ i, d i) = r.target ∧ starts r.widths d ≤ 2
theorem mem_words (d : r.Word) : d ∈ r.words ↔ r.Valid d := by
 simp only [words, mem_filter, mem_box, Valid]
theorem mem_reachable (d : r.Word) : d ∈ r.reachable ↔ d ∈ box r.widths ∧ r.Covers d := by
 simp [reachable, covered, widths, rules, Covers]
theorem mem_selected (d : r.Word) : d ∈ r.selected ↔ r.Screened d := by
 simp only [selected, mem_filter, mem_reachable, mem_box, Screened, Valid]
 exact ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩,
  fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩⟩
def Fits := r.target < span ∧ (∑ i, r.widths i) < span ∧ (∏ i, r.widths i) < radix
instance : Decidable r.Fits := by unfold Fits; infer_instance
def value (gap : ℕ) := packed gap r.front r.front * foldPairs gap r.back r.rules r.back
def census :=
 let v := r.value span
 (coeff (packed 0 r.widths r.widths) r.target,
  coeff (r.value 0) r.target,
  coeff v r.target + coeff v (r.target + span) + coeff v (r.target + span * 2))
theorem box_small (fit : r.Fits) : (box r.widths).card < radix := by
 simp only [box, Fintype.card_piFinset, card_range]
 exact fit.2.2
theorem coeff_value (fit : r.Fits) (gap k : ℕ) :
  coeff (r.value gap) k = (r.reachable.filter fun d => degree gap r.widths d = k).card := by
 have hr : r.reachable.card < radix :=
  lt_of_le_of_lt (card_filter_le _ _) (r.box_small fit)
 rw [value, packed_covered _ _ _ _ _ (fun _ => le_rfl)]
 exact coeff_sum r.reachable (degree gap r.widths) k hr
theorem census_eq (fit : r.Fits) :
  r.census = (r.words.card, r.admissible.card, r.selected.card) := by
 unfold census
 dsimp only
 rw [packed_eq _ _ _ (fun _ => le_rfl), coeff_sum _ _ _ (r.box_small fit),
  r.coeff_value fit, r.coeff_value fit, r.coeff_value fit, r.coeff_value fit]
 refine Prod.ext ?_ (Prod.ext ?_ ?_)
 · simp only [degree, zero_mul, add_zero, words]
 · simp only [degree, zero_mul, add_zero, admissible]
 simp only [selected, card_filter, ← sum_add_distrib]
 apply sum_congr rfl
 intro d hd
 have hw := mem_box.mp ((r.mem_reachable d).mp hd).1
 have hs : (∑ i, d i) < span :=
  lt_of_le_of_lt (sum_le_sum fun i _ => (hw i).le) fit.2.1
 have ht := fit.1
 unfold degree span
 unfold span at hs ht
 split_ifs <;> omega
end Row
#print axioms Row.mem_selected
#print axioms Row.census_eq
end Uniform2753.CountScreen
