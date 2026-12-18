import Flex
namespace Short2755.Primary.Flex
open Windows Coverage Credit
set_option maxHeartbeats 150000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def tighter : ℚ := 999925370/10^9

theorem rangeCheck (w : Row) (hw : w ∈ tightTable) :
    allowance*bill131 .equal w ≤ tighter/2^127 ∧
    (w.cap = 1024 → (999925369/10^9)/2^127 < allowance*bill131 .equal w) := by
  simp [tightTable] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem closeTighter (q : ℕ) (low : 761376 ≤ q) (high : q ≤ 2^127) (p : ℚ)
    (raw : Row → Raw) (inputs : ∀ w ∈ tightTable, Bounds w (raw w))
    (rates : ∀ w (_hw : w ∈ tightTable), w.lo ≤ q → q ≤ w.hi →
      Ready w (raw w) → ∀ data, momentsOK data w →
      ∃ t e : ℚ, p ≤ allowance * combined131 q t e ∧
        t ≤ tier*(q*tape131 .equal w)+2/2^160 ∧ e ≤ q*early131 w) :
    p ≤ q * (tighter/2^127) := by
  obtain ⟨w,hw,hl,hh⟩ := tightCovered q low high
  obtain ⟨data,hd⟩ := moments131 w hw
  obtain ⟨t,e,h,ht,he⟩ := rates w hw hl hh (ready hw (inputs w hw)) data hd
  have ok := checked .equal w hw
  have hb := (rangeCheck w hw).1
  refine h.trans ?_
  calc
    _ ≤ allowance * (q * bill131 .equal w) :=
      mul_le_mul_of_nonneg_left (compose131 (checked .equal w hw) hl ht he) (by unfold allowance; positivity)
    _ = q * (allowance * bill131 .equal w) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)



#print axioms rangeCheck
#print axioms closeTighter
end Short2755.Primary.Flex
