import Uniform2753CountScreen

/-!
Compute the cardinalities of the original word space, its covering subset and the
screened subset. A gap of 1200 separates different start counts since even the sum
of all digit widths is smaller. Use gap zero for the two unscreened counts.
-/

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

theorem mem_admissible (d : r.Word) : d ∈ r.admissible ↔ r.Valid d ∧ r.Covers d := by
  simp only [admissible, mem_filter, mem_reachable, mem_box, Valid, and_right_comm]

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

/-- The first two columns agree with newNX and newNS of Uniform2753Bridge.
Keep them here so a checkout without the excluded tables can check the counts. -/
def examined : ℕ → ℕ
  | 0 => 3277700015397539168787054512441760
  | 1 => 3133848225165727269093951078903182
  | 2 => 3125430406857011707020086152918290
  | _ => 3148529139868753445447607718517575

def covering : ℕ → ℕ
  | 0 => 3277622706240811086687925888731159
  | 1 => 3133767108444647209476361534146873
  | 2 => 3125354490480436377892997946621546
  | _ => 3148449763139801128391180769370194

def accepted : ℕ → ℕ
  | 0 => 3276526144358588275813014649465837
  | 1 => 3127270784207558939199338161207618
  | 2 => 3124360516055023266339040816760370
  | _ => 3141662660077027915844630148661146

theorem fits : ∀ l < 4, (layer l).Fits := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
set_option exponentiation.threshold 100000 in
theorem evaluated : ∀ l < 4, (layer l).census = (examined l, covering l, accepted l) := by
  decide +kernel

theorem counts {l : ℕ} (hl : l < 4) :
    (layer l).words.card = examined l ∧ (layer l).admissible.card = covering l ∧
    (layer l).selected.card = accepted l := by
  simpa only [Prod.mk.injEq] using ((layer l).census_eq (fits l hl)).symm.trans (evaluated l hl)

#print axioms Row.mem_selected
#print axioms Row.census_eq
#print axioms counts
end Uniform2753.CountScreen
