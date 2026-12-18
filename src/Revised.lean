import JoinedTargets
namespace Short2755.Primary.Grid.Join
open Windows Coverage Credit
set_option maxHeartbeats 50000000
def revised (w : Row) : ℕ × ℕ × ℕ × ℕ := match w.cap with
  | 1024 => (25030148, 25172990, 25316984, 26053520)
  | 611382492 => (25040378, 25183606, 25327988, 26066214)
  | 2056437386 => (25064590, 25208731, 25354035, 26096266)
  | 5333738689 => (25119695, 25265923, 25413331, 26164701)
  | 12148001999 => (25235097, 25385733, 25537583, 26308190)
  | 23265933138 => (25425783, 25583804, 25743099, 26545772)
  | 39128479546 => (25702885, 25871863, 26042204, 26892087)
  | 55336026449 => (25991985, 26172671, 26354814, 27254692)
  | 71761947897 => (26290936, 26484016, 26678653, 27630996)
  | _ => (0,0,0,0)
def within (w : Row) (n reserve : ℕ) : Prop := (n : ℚ) + planned + reserve ≤ Flex.available w * (10^9 : ℚ)
instance (w : Row) (n r : ℕ) : Decidable (within w n r) := by unfold within; infer_instance
theorem threeBudget (w : Row) (hw : w ∈ tightTable) :
    within w (revised w).1 1128452 := by
  simp [tightTable] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
#print axioms threeBudget
theorem freshBudget (w : Row) (hw : w ∈ tightTable) :
    within w (revised w).2.1 985610 := by
  simp [tightTable] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
#print axioms freshBudget
theorem fixedBudget (w : Row) (hw : w ∈ tightTable) :
    within w (revised w).2.2.1 841616 := by
  simp [tightTable] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
#print axioms fixedBudget
theorem refundBudget (w : Row) (hw : w ∈ tightTable) :
    within w (revised w).2.2.2 105080 := by
  simp [tightTable] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
#print axioms refundBudget
def guardRefund (w : Row) : ℕ := match w.cap with
  | 1024 => 26063210
  | 611382492 => 26075956
  | 2056437386 => 26106131
  | 5333738689 => 26174848
  | 12148001999 => 26318940
  | 23265933138 => 26557552
  | 39128479546 => 26905436
  | 55336026449 => 27269768
  | 71761947897 => 27647956
  | _ => 0
theorem guardRefundBudget (w : Row) (hw : w ∈ tightTable) :
    within w (guardRefund w) 95390 := by
  simp [tightTable] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
#print axioms guardRefundBudget
theorem revisedBounds {w : Row} {r : Raw} (s : Witness w r)
    {n reserve : ℕ} (funds : within w n reserve) (pos : 0 ≤ (part true w).m)
    (h : (s.es.map Entry.charge).sum + s.extra ≤
      ((n : ℚ) + planned + reserve)/10^9 * (part true w).m) :
    Flex.Bounds w r := by
  apply connect s
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ pos
  exact (div_le_iff₀ (by norm_num : (0:ℚ) < 10^9)).mpr funds
#print axioms revisedBounds
end Short2755.Primary.Grid.Join

namespace Short2755.Primary.Grid.Join
open Windows Coverage Credit

-- Any of the four verified envelopes can be used at each window.
theorem closeRevised (q : ℕ) (low : 761376 ≤ q) (high : q ≤ 2^127) (p : ℚ)
    (raw : Row → Raw)
    (inputs : ∀ w ∈ tightTable, ∃ (s : Witness w (raw w)) (n reserve : ℕ),
      within w n reserve ∧
      (s.es.map Entry.charge).sum + s.extra ≤
        ((n : ℚ) + planned + reserve)/10^9 * (part true w).m)
    (rates : ∀ w (_hw : w ∈ tightTable), w.lo ≤ q → q ≤ w.hi →
      Flex.Ready w (raw w) → ∀ data, momentsOK data w →
      ∃ t e : ℚ, p ≤ allowance * combined131 q t e ∧
        t ≤ tier*(q*tape131 .equal w)+2/2^160 ∧ e ≤ q*early131 w) :
    p ≤ q * (Flex.tighter/2^127) := by
  apply Flex.closeTighter q low high p raw _ rates
  intro w hw
  obtain ⟨s,_,_,funds,h⟩ := inputs w hw
  exact revisedBounds s funds (targets w hw).1 h
#print axioms closeRevised
end Short2755.Primary.Grid.Join

namespace Short2755.Primary.Grid.Join
open Windows Coverage Credit

-- Specialize to full direct overflow. No exit law or wrap factor for that term.
theorem closeRefund (q : ℕ) (low : 761376 ≤ q) (high : q ≤ 2^127) (p : ℚ)
    (raw : Row → Raw)
    (inputs : ∀ w ∈ tightTable, ∃ s : Witness w (raw w),
      (s.es.map Entry.charge).sum + s.extra ≤
        (((revised w).2.2.2 : ℚ) + planned)/10^9 * (part true w).m)
    (rates : ∀ w (_hw : w ∈ tightTable), w.lo ≤ q → q ≤ w.hi →
      Flex.Ready w (raw w) → ∀ data, momentsOK data w →
      ∃ t e : ℚ, p ≤ allowance * combined131 q t e ∧
        t ≤ tier*(q*tape131 .equal w)+2/2^160 ∧ e ≤ q*early131 w) :
    p ≤ q * (Flex.tighter/2^127) := by
  apply closeRevised q low high p raw _ rates
  intro w hw
  obtain ⟨s,prices⟩ := inputs w hw
  refine ⟨s,_,_,refundBudget w hw,prices.trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (targets w hw).1
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact le_add_of_nonneg_right (by positivity)
#print axioms closeRefund
end Short2755.Primary.Grid.Join

