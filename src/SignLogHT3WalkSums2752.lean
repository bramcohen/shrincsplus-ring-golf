import SignLogHT3WalkStart2752

/-!
The four capacity sums of SignLogHT3WalkReturn2752 ("A common account for both passes") and
the closing inequalities of its price.

`C = Σ Cⱼ = 59570`, `Q = Σ Cⱼ² = 119499898` over the nodes `2 ≤ j < 824`;
`D = Σ Dⱼ = 29785`, `R = Σ Dⱼ² = 59749949` over the joins `1 ≤ j < 412`, with `Dⱼ = cap (2j)`;
`N = 3C + 3D + 824 = 268889`; walk ordinary `≤ 24Q + 14R + 1500N = 4107830338`;
with the prefix (`90000000`, `380724` blocks) the totals clear the gate.
-/
set_option autoImplicit false

namespace Alias29.U2752.SignerLog.HT3Walk

/-- `Dⱼ`, the capacity of either child of join `j`. -/
def kidCap (j : Nat) : Nat := cap (2 * j)

def sumC : Nat := ∑ j ∈ nodes, cap j
def sumQ : Nat := ∑ j ∈ nodes, cap j * cap j
def sumD : Nat := ∑ j ∈ joins, kidCap j
def sumR : Nat := ∑ j ∈ joins, kidCap j * kidCap j

theorem sumC_eq : sumC = 59570 := by decide +kernel
theorem sumQ_eq : sumQ = 119499898 := by decide +kernel
theorem sumD_eq : sumD = 29785 := by decide +kernel
theorem sumR_eq : sumR = 59749949 := by decide +kernel

theorem sum_pair : 2 * sumD = sumC := by rw [sumD_eq, sumC_eq]
theorem sumsq_pair : 2 * sumR = sumQ := by rw [sumR_eq, sumQ_eq]

/-- The number of linear allowances: insertions `2C`, uses `C`, draws `2D`, rows `D`, frames. -/
def allowances : Nat := 2 * sumC + sumC + 2 * sumD + sumD + 824

theorem allowances_eq : allowances = 268889 := by
  unfold allowances; rw [sumC_eq, sumD_eq]

/-- The walk's ordinary bound. -/
def walkOrdinary : Nat := 24 * sumQ + 14 * sumR + 1500 * allowances

theorem walkOrdinary_eq : walkOrdinary = 4107830338 := by
  unfold walkOrdinary; rw [sumQ_eq, sumR_eq, allowances_eq]

def walkBlocks : Nat := 2 * sumC

theorem walkBlocks_eq : walkBlocks = 119140 := by unfold walkBlocks; rw [sumC_eq]

/-- With the prefix up to the first seek. -/
theorem total_ordinary : 90000000 + walkOrdinary = 4197830338 ∧ 4197830338 < 4408522852 := by
  rw [walkOrdinary_eq]; omega

theorem total_blocks : 380724 + walkBlocks = 499864 ∧ 499864 < 609051 := by
  rw [walkBlocks_eq]; omega

theorem total_steps : 4197830338 + 499864 = 4198330202 ∧ 4198330202 < 4416094483 := by omega

#print axioms walkOrdinary_eq
#print axioms total_ordinary

end Alias29.U2752.SignerLog.HT3Walk
