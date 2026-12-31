import WeakMask
namespace Short2755.Primary.RootGame.CellChoice.Build.Weak
open Windows RateAudit Finset FitsCert Distinct HighTail
open _root_.Short2755.Primary.Grid.Join.Measure
open KeyTail
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
set_option exponentiation.threshold 10000
open ShrincsGolfCandidate.CodeW Grid.Join.CoverageSplit
def fee (k : Fin 3) (n : ℕ) := hits (PrefixMean.full k) n []
theorem valid (k : Fin 3) (n : ℕ) : 0 ≤ fee k n ∧ fee k n ≤ 1 := by
  suffices ∀ H, 0 ≤ hits (PrefixMean.full k) n H ∧ hits (PrefixMean.full k) n H ≤ 1 from this []
  induction n with
  | zero =>
    intro H
    refine ⟨PrefixMean.positive _ _, ?_⟩
    rw [hits,PrefixMean.full]
    exact (umean_mono (g:=fun _ => (1:ℚ)) (fun _ => by split <;> norm_num)).trans_eq (umean_const _ _)
  | succ n ih =>
    intro H
    rw [hits]
    exact ⟨umean_nonneg fun x => (ih (x::H)).1,
      (umean_mono fun x => (ih (x::H)).2).trans_eq (umean_const _ _)⟩

variable (a : Failures) (h : usable a)
theorem weights (j : P) (mem : j ∈ surviving a) :
    0 ≤ (draw clean).wt j ∧ (draw clean).wt j ≤ (masked a h).wt j ∧
    (masked a h).wt j ≤ 36/Second.Zw ∧ (masked a h).wt j ≤ ratio*(draw clean).wt j := by
  have lo : (Second.Zw:ℚ) ≤ mass a := by exact_mod_cast (lower a h).1
  have hi : (mass a:ℚ) ≤ Z := by exact_mod_cast (lower a h).2
  have zw : 0 < (Second.Zw:ℚ) := by decide +kernel
  have m := zw.trans_le lo
  have z := m.trans_le hi
  have lim : (slot (cls j):ℚ) ≤ 36 := (by decide +kernel : ∀ t : Fin 3, (slot t:ℚ) ≤ 36) _
  rw [cleanWt,show (masked a h).wt j = rate (mass a) (cls j) from if_pos mem]
  unfold rate
  refine ⟨by positivity,div_le_div_of_nonneg_left (by positivity) m hi,
    (div_le_div_of_nonneg_right lim m.le).trans (div_le_div_of_nonneg_left (by norm_num) zw lo),?_⟩
  refine (div_le_div_of_nonneg_left (by positivity) zw lo).trans_eq ?_
  unfold ratio
  field_simp

def mean (n : ℕ) := (masked a h).ev fun j =>
  single ((masked a h).wt j) (fee (cls j)) n 0

theorem compare (n : ℕ) (hn : n ≤ 2^40+71761947897) :
    mean a h n ≤ ratio^94 * PrefixMean.average clean n + tail := by
  have rp : 0 ≤ ratio := le_trans zero_le_one ratioOne
  have tt : 0 ≤ tail := by unfold tail; positivity
  have e : (∑ j, (masked a h).wt j * tail) = tail := by rw [←sum_mul,(masked a h).unit,one_mul]
  unfold mean PrefixMean.average Law.ev
  conv_rhs => rhs; rw [←e]
  rw [mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro j _
  let p := (masked a h).wt j
  let t := (draw clean).wt j
  have nn := PrefixMean.zeroLess ((draw clean).pos j) (show t ≤ 1 by
    unfold t
    rw [cleanWt]
    exact (by decide +kernel : ∀ k : Fin 3, rate Z k ≤ 1) _) (cls j) n
  by_cases mem : j ∈ surviving a
  · obtain ⟨ht,le,pu,b⟩ := weights a h j mem
    have hp := ht.trans le
    have u := pu.trans (by decide +kernel : (36:ℚ)/Second.Zw ≤ 1)
    have main := (changeRate _ (valid (cls j)) ht le u b n 0 94).trans
      (add_le_add le_rfl (tailBound hn hp pu))
    refine (mul_le_mul_of_nonneg_left main hp).trans ?_
    rw [mul_add]
    apply add_le_add _ le_rfl
    apply (mul_le_mul_of_nonneg_right b (mul_nonneg (pow_nonneg rp _) nn)).trans_eq
    change ratio*t*(ratio^93 * single t (fee (cls j)) n 0) =
      ratio^94*(t * single t (fee (cls j)) n 0)
    ring
  · have z : (masked a h).wt j = 0 := if_neg mem
    rw [z,zero_mul,zero_mul,add_zero]
    exact mul_nonneg (pow_nonneg rp _) (mul_nonneg ((draw clean).pos j) nn)
#print axioms compare
end
end Short2755.Primary.RootGame.CellChoice.Build.Weak
-- probe orig032 1231
