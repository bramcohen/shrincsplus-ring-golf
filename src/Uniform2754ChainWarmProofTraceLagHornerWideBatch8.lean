import Uniform2754ChainWarmProofTraceLagHornerData
import Uniform2754ChainWarmProofTraceLagHornerFinal
import Uniform2754ChainWarmProofTraceLagTri8
namespace WarmCore.Intake.Light.Lag.Horner.WideCohort8
set_option maxRecDepth 50000
set_option maxHeartbeats 600000000
set_option exponentiation.threshold 65536

def input0 : Deck := warmDeck 8 0 1 LagTri8.k0
theorem exact0 : cohort 8 0 (restore input0) = LagTri8.k0 := by decide +kernel
#print axioms exact0

def input1 : Deck := warmDeck 8 1 1 LagTri8.k1
theorem exact1 : cohort 8 1 (restore input1) = LagTri8.k1 := by decide +kernel
#print axioms exact1

def input2 : Deck := warmDeck 8 2 1 LagTri8.k2
theorem exact2 : cohort 8 2 (restore input2) = LagTri8.k2 := by decide +kernel
#print axioms exact2

def input3 : Deck := warmDeck 8 3 1 LagTri8.k3
theorem exact3 : cohort 8 3 (restore input3) = LagTri8.k3 := by decide +kernel
#print axioms exact3

def input4 : Deck := warmDeck 8 4 1 LagTri8.k4
theorem exact4 : cohort 8 4 (restore input4) = LagTri8.k4 := by decide +kernel
#print axioms exact4

def input5 : Deck := warmDeck 8 5 1 LagTri8.k5
theorem exact5 : cohort 8 5 (restore input5) = LagTri8.k5 := by decide +kernel
#print axioms exact5
end WarmCore.Intake.Light.Lag.Horner.WideCohort8
namespace WarmCore.Intake.Light.Lag.Horner.WideCohort8.Side0Moment1
set_option maxRecDepth 50000
set_option maxHeartbeats 600000000
set_option exponentiation.threshold 65536

def expected0 : Rows := warmRows 8 0 1 5 0 1 LagTri8.k0
theorem verified0 : firstStage 8 5 false 1 8 input0 = expected0 := by decide +kernel
#print axioms verified0

def expected1 : Rows := warmRows 8 1 1 4 0 1 LagTri8.k1
theorem verified1 : firstStage 8 4 false 1 7 input1 = expected1 := by decide +kernel
#print axioms verified1

def expected2 : Rows := warmRows 8 2 1 3 0 1 LagTri8.k2
theorem verified2 : firstStage 8 3 false 1 6 input2 = expected2 := by decide +kernel
#print axioms verified2

def expected3 : Rows := warmRows 8 3 1 2 0 1 LagTri8.k3
theorem verified3 : firstStage 8 2 false 1 5 input3 = expected3 := by decide +kernel
#print axioms verified3

def expected4 : Rows := warmRows 8 4 1 1 0 1 LagTri8.k4
theorem verified4 : firstStage 8 1 false 1 4 input4 = expected4 := by decide +kernel
#print axioms verified4

def expected5 : Rows := warmRows 8 5 1 0 0 1 LagTri8.k5
theorem verified5 : firstStage 8 0 false 1 3 input5 = expected5 := by decide +kernel
#print axioms verified5
end WarmCore.Intake.Light.Lag.Horner.WideCohort8.Side0Moment1
namespace WarmCore.Intake.Light.Lag.Horner.WideCohort8.Side0Moment2
set_option maxRecDepth 50000
set_option maxHeartbeats 600000000
set_option exponentiation.threshold 65536

def expected0 : Rows := warmRows 8 0 1 5 0 2 LagTri8.k0
theorem verified0 : firstStage 8 5 false 2 8 input0 = expected0 := by decide +kernel
#print axioms verified0

def expected1 : Rows := warmRows 8 1 1 4 0 2 LagTri8.k1
theorem verified1 : firstStage 8 4 false 2 7 input1 = expected1 := by decide +kernel
#print axioms verified1

def expected2 : Rows := warmRows 8 2 1 3 0 2 LagTri8.k2
theorem verified2 : firstStage 8 3 false 2 6 input2 = expected2 := by decide +kernel
#print axioms verified2

def expected3 : Rows := warmRows 8 3 1 2 0 2 LagTri8.k3
theorem verified3 : firstStage 8 2 false 2 5 input3 = expected3 := by decide +kernel
#print axioms verified3

def expected4 : Rows := warmRows 8 4 1 1 0 2 LagTri8.k4
theorem verified4 : firstStage 8 1 false 2 4 input4 = expected4 := by decide +kernel
#print axioms verified4

def expected5 : Rows := warmRows 8 5 1 0 0 2 LagTri8.k5
theorem verified5 : firstStage 8 0 false 2 3 input5 = expected5 := by decide +kernel
#print axioms verified5
end WarmCore.Intake.Light.Lag.Horner.WideCohort8.Side0Moment2
namespace WarmCore.Intake.Light.Lag.Horner.WideCohort8.Side1Moment1
set_option maxRecDepth 50000
set_option maxHeartbeats 600000000
set_option exponentiation.threshold 65536

def expected0 : Rows := warmRows 8 0 1 5 1 1 LagTri8.k0
theorem verified0 : firstStage 8 5 true 1 8 input0 = expected0 := by decide +kernel
#print axioms verified0

def expected1 : Rows := warmRows 8 1 1 4 1 1 LagTri8.k1
theorem verified1 : firstStage 8 4 true 1 7 input1 = expected1 := by decide +kernel
#print axioms verified1

def expected2 : Rows := warmRows 8 2 1 3 1 1 LagTri8.k2
theorem verified2 : firstStage 8 3 true 1 6 input2 = expected2 := by decide +kernel
#print axioms verified2

def expected3 : Rows := warmRows 8 3 1 2 1 1 LagTri8.k3
theorem verified3 : firstStage 8 2 true 1 5 input3 = expected3 := by decide +kernel
#print axioms verified3

def expected4 : Rows := warmRows 8 4 1 1 1 1 LagTri8.k4
theorem verified4 : firstStage 8 1 true 1 4 input4 = expected4 := by decide +kernel
#print axioms verified4

def expected5 : Rows := warmRows 8 5 1 0 1 1 LagTri8.k5
theorem verified5 : firstStage 8 0 true 1 3 input5 = expected5 := by decide +kernel
#print axioms verified5
end WarmCore.Intake.Light.Lag.Horner.WideCohort8.Side1Moment1
namespace WarmCore.Intake.Light.Lag.Horner.WideCohort8.Side1Moment2
set_option maxRecDepth 50000
set_option maxHeartbeats 600000000
set_option exponentiation.threshold 65536

def expected0 : Rows := warmRows 8 0 1 5 1 2 LagTri8.k0
theorem verified0 : firstStage 8 5 true 2 8 input0 = expected0 := by decide +kernel
#print axioms verified0

def expected1 : Rows := warmRows 8 1 1 4 1 2 LagTri8.k1
theorem verified1 : firstStage 8 4 true 2 7 input1 = expected1 := by decide +kernel
#print axioms verified1

def expected2 : Rows := warmRows 8 2 1 3 1 2 LagTri8.k2
theorem verified2 : firstStage 8 3 true 2 6 input2 = expected2 := by decide +kernel
#print axioms verified2

def expected3 : Rows := warmRows 8 3 1 2 1 2 LagTri8.k3
theorem verified3 : firstStage 8 2 true 2 5 input3 = expected3 := by decide +kernel
#print axioms verified3

def expected4 : Rows := warmRows 8 4 1 1 1 2 LagTri8.k4
theorem verified4 : firstStage 8 1 true 2 4 input4 = expected4 := by decide +kernel
#print axioms verified4

def expected5 : Rows := warmRows 8 5 1 0 1 2 LagTri8.k5
theorem verified5 : firstStage 8 0 true 2 3 input5 = expected5 := by decide +kernel
#print axioms verified5
end WarmCore.Intake.Light.Lag.Horner.WideCohort8.Side1Moment2
namespace WarmCore.Intake.Light.Lag.Horner.WideCohort8
set_option maxRecDepth 50000
set_option maxHeartbeats 600000000
set_option exponentiation.threshold 65536

theorem Side0Moment1.fit0 : fits 8 5 false 1 8 input0 = true := by decide +kernel
theorem Side0Moment1.exact0 : Certifies 8 5 false 1 8 input0 Side0Moment1.expected0 :=
  certify Side0Moment1.fit0 Side0Moment1.verified0
#print axioms Side0Moment1.exact0

theorem Side0Moment1.fit1 : fits 8 4 false 1 7 input1 = true := by decide +kernel
theorem Side0Moment1.exact1 : Certifies 8 4 false 1 7 input1 Side0Moment1.expected1 :=
  certify Side0Moment1.fit1 Side0Moment1.verified1
#print axioms Side0Moment1.exact1

theorem Side0Moment1.fit2 : fits 8 3 false 1 6 input2 = true := by decide +kernel
theorem Side0Moment1.exact2 : Certifies 8 3 false 1 6 input2 Side0Moment1.expected2 :=
  certify Side0Moment1.fit2 Side0Moment1.verified2
#print axioms Side0Moment1.exact2

theorem Side0Moment1.fit3 : fits 8 2 false 1 5 input3 = true := by decide +kernel
theorem Side0Moment1.exact3 : Certifies 8 2 false 1 5 input3 Side0Moment1.expected3 :=
  certify Side0Moment1.fit3 Side0Moment1.verified3
#print axioms Side0Moment1.exact3

theorem Side0Moment1.fit4 : fits 8 1 false 1 4 input4 = true := by decide +kernel
theorem Side0Moment1.exact4 : Certifies 8 1 false 1 4 input4 Side0Moment1.expected4 :=
  certify Side0Moment1.fit4 Side0Moment1.verified4
#print axioms Side0Moment1.exact4

theorem Side0Moment1.fit5 : fits 8 0 false 1 3 input5 = true := by decide +kernel
theorem Side0Moment1.exact5 : Certifies 8 0 false 1 3 input5 Side0Moment1.expected5 :=
  certify Side0Moment1.fit5 Side0Moment1.verified5
#print axioms Side0Moment1.exact5

theorem Side0Moment2.fit0 : fits 8 5 false 2 8 input0 = true := by decide +kernel
theorem Side0Moment2.exact0 : Certifies 8 5 false 2 8 input0 Side0Moment2.expected0 :=
  certify Side0Moment2.fit0 Side0Moment2.verified0
#print axioms Side0Moment2.exact0

theorem Side0Moment2.fit1 : fits 8 4 false 2 7 input1 = true := by decide +kernel
theorem Side0Moment2.exact1 : Certifies 8 4 false 2 7 input1 Side0Moment2.expected1 :=
  certify Side0Moment2.fit1 Side0Moment2.verified1
#print axioms Side0Moment2.exact1

theorem Side0Moment2.fit2 : fits 8 3 false 2 6 input2 = true := by decide +kernel
theorem Side0Moment2.exact2 : Certifies 8 3 false 2 6 input2 Side0Moment2.expected2 :=
  certify Side0Moment2.fit2 Side0Moment2.verified2
#print axioms Side0Moment2.exact2

theorem Side0Moment2.fit3 : fits 8 2 false 2 5 input3 = true := by decide +kernel
theorem Side0Moment2.exact3 : Certifies 8 2 false 2 5 input3 Side0Moment2.expected3 :=
  certify Side0Moment2.fit3 Side0Moment2.verified3
#print axioms Side0Moment2.exact3

theorem Side0Moment2.fit4 : fits 8 1 false 2 4 input4 = true := by decide +kernel
theorem Side0Moment2.exact4 : Certifies 8 1 false 2 4 input4 Side0Moment2.expected4 :=
  certify Side0Moment2.fit4 Side0Moment2.verified4
#print axioms Side0Moment2.exact4

theorem Side0Moment2.fit5 : fits 8 0 false 2 3 input5 = true := by decide +kernel
theorem Side0Moment2.exact5 : Certifies 8 0 false 2 3 input5 Side0Moment2.expected5 :=
  certify Side0Moment2.fit5 Side0Moment2.verified5
#print axioms Side0Moment2.exact5

theorem Side1Moment1.fit0 : fits 8 5 true 1 8 input0 = true := by decide +kernel
theorem Side1Moment1.exact0 : Certifies 8 5 true 1 8 input0 Side1Moment1.expected0 :=
  certify Side1Moment1.fit0 Side1Moment1.verified0
#print axioms Side1Moment1.exact0

theorem Side1Moment1.fit1 : fits 8 4 true 1 7 input1 = true := by decide +kernel
theorem Side1Moment1.exact1 : Certifies 8 4 true 1 7 input1 Side1Moment1.expected1 :=
  certify Side1Moment1.fit1 Side1Moment1.verified1
#print axioms Side1Moment1.exact1

theorem Side1Moment1.fit2 : fits 8 3 true 1 6 input2 = true := by decide +kernel
theorem Side1Moment1.exact2 : Certifies 8 3 true 1 6 input2 Side1Moment1.expected2 :=
  certify Side1Moment1.fit2 Side1Moment1.verified2
#print axioms Side1Moment1.exact2

theorem Side1Moment1.fit3 : fits 8 2 true 1 5 input3 = true := by decide +kernel
theorem Side1Moment1.exact3 : Certifies 8 2 true 1 5 input3 Side1Moment1.expected3 :=
  certify Side1Moment1.fit3 Side1Moment1.verified3
#print axioms Side1Moment1.exact3

theorem Side1Moment1.fit4 : fits 8 1 true 1 4 input4 = true := by decide +kernel
theorem Side1Moment1.exact4 : Certifies 8 1 true 1 4 input4 Side1Moment1.expected4 :=
  certify Side1Moment1.fit4 Side1Moment1.verified4
#print axioms Side1Moment1.exact4

theorem Side1Moment1.fit5 : fits 8 0 true 1 3 input5 = true := by decide +kernel
theorem Side1Moment1.exact5 : Certifies 8 0 true 1 3 input5 Side1Moment1.expected5 :=
  certify Side1Moment1.fit5 Side1Moment1.verified5
#print axioms Side1Moment1.exact5

theorem Side1Moment2.fit0 : fits 8 5 true 2 8 input0 = true := by decide +kernel
theorem Side1Moment2.exact0 : Certifies 8 5 true 2 8 input0 Side1Moment2.expected0 :=
  certify Side1Moment2.fit0 Side1Moment2.verified0
#print axioms Side1Moment2.exact0

theorem Side1Moment2.fit1 : fits 8 4 true 2 7 input1 = true := by decide +kernel
theorem Side1Moment2.exact1 : Certifies 8 4 true 2 7 input1 Side1Moment2.expected1 :=
  certify Side1Moment2.fit1 Side1Moment2.verified1
#print axioms Side1Moment2.exact1

theorem Side1Moment2.fit2 : fits 8 3 true 2 6 input2 = true := by decide +kernel
theorem Side1Moment2.exact2 : Certifies 8 3 true 2 6 input2 Side1Moment2.expected2 :=
  certify Side1Moment2.fit2 Side1Moment2.verified2
#print axioms Side1Moment2.exact2

theorem Side1Moment2.fit3 : fits 8 2 true 2 5 input3 = true := by decide +kernel
theorem Side1Moment2.exact3 : Certifies 8 2 true 2 5 input3 Side1Moment2.expected3 :=
  certify Side1Moment2.fit3 Side1Moment2.verified3
#print axioms Side1Moment2.exact3

theorem Side1Moment2.fit4 : fits 8 1 true 2 4 input4 = true := by decide +kernel
theorem Side1Moment2.exact4 : Certifies 8 1 true 2 4 input4 Side1Moment2.expected4 :=
  certify Side1Moment2.fit4 Side1Moment2.verified4
#print axioms Side1Moment2.exact4

theorem Side1Moment2.fit5 : fits 8 0 true 2 3 input5 = true := by decide +kernel
theorem Side1Moment2.exact5 : Certifies 8 0 true 2 3 input5 Side1Moment2.expected5 :=
  certify Side1Moment2.fit5 Side1Moment2.verified5
#print axioms Side1Moment2.exact5
end WarmCore.Intake.Light.Lag.Horner.WideCohort8
namespace WarmCore.Intake.Light.Lag.Horner.WideCohort8
set_option maxRecDepth 18000
set_option maxHeartbeats 900000

def Side0Moment1.rows : ℕ → Rows
  | 0 => Side0Moment1.expected0
  | 1 => Side0Moment1.expected1
  | 2 => Side0Moment1.expected2
  | 3 => Side0Moment1.expected3
  | 4 => Side0Moment1.expected4
  | 5 => Side0Moment1.expected5
  | _ => []
theorem Side0Moment1.allRows :
    ∀ k ≤ 5, ∃ D : Deck, cohort 8 k (restore D) = cohort 8 k LagTri8.W ∧
      Certifies 8 (5-k) false 1 (8-k) D (Side0Moment1.rows k) := by
  intro k hk
  interval_cases k
  · exact ⟨input0,Eq.trans WideCohort8.exact0 (Eq.symm LagTri8.cohort0),Side0Moment1.exact0⟩
  · exact ⟨input1,Eq.trans WideCohort8.exact1 (Eq.symm LagTri8.cohort1),Side0Moment1.exact1⟩
  · exact ⟨input2,Eq.trans WideCohort8.exact2 (Eq.symm LagTri8.cohort2),Side0Moment1.exact2⟩
  · exact ⟨input3,Eq.trans WideCohort8.exact3 (Eq.symm LagTri8.cohort3),Side0Moment1.exact3⟩
  · exact ⟨input4,Eq.trans WideCohort8.exact4 (Eq.symm LagTri8.cohort4),Side0Moment1.exact4⟩
  · exact ⟨input5,Eq.trans WideCohort8.exact5 (Eq.symm LagTri8.cohort5),Side0Moment1.exact5⟩

def Side1Moment1.rows : ℕ → Rows
  | 0 => Side1Moment1.expected0
  | 1 => Side1Moment1.expected1
  | 2 => Side1Moment1.expected2
  | 3 => Side1Moment1.expected3
  | 4 => Side1Moment1.expected4
  | 5 => Side1Moment1.expected5
  | _ => []
theorem Side1Moment1.allRows :
    ∀ k ≤ 5, ∃ D : Deck, cohort 8 k (restore D) = cohort 8 k LagTri8.W ∧
      Certifies 8 (5-k) true 1 (8-k) D (Side1Moment1.rows k) := by
  intro k hk
  interval_cases k
  · exact ⟨input0,Eq.trans WideCohort8.exact0 (Eq.symm LagTri8.cohort0),Side1Moment1.exact0⟩
  · exact ⟨input1,Eq.trans WideCohort8.exact1 (Eq.symm LagTri8.cohort1),Side1Moment1.exact1⟩
  · exact ⟨input2,Eq.trans WideCohort8.exact2 (Eq.symm LagTri8.cohort2),Side1Moment1.exact2⟩
  · exact ⟨input3,Eq.trans WideCohort8.exact3 (Eq.symm LagTri8.cohort3),Side1Moment1.exact3⟩
  · exact ⟨input4,Eq.trans WideCohort8.exact4 (Eq.symm LagTri8.cohort4),Side1Moment1.exact4⟩
  · exact ⟨input5,Eq.trans WideCohort8.exact5 (Eq.symm LagTri8.cohort5),Side1Moment1.exact5⟩

def table1 (d : ℕ) := if d ≤ 1 then Side1Moment1.rows else Side0Moment1.rows

theorem ready1 (d : ℕ) :
    ∀ k ≤ 5, ∃ D : Deck, cohort 8 k (restore D) = cohort 8 k LagTri8.W ∧
      Certifies 8 (5-k) (decide (d≤1)) 1 (8-k) D (table1 d k) := by
  by_cases e : d≤1
  · simp only [table1,e,if_true,decide_true]
    exact Side1Moment1.allRows
  · simp only [table1,e,if_false,decide_false]
    exact Side0Moment1.allRows
#print axioms ready1

def Side0Moment2.rows : ℕ → Rows
  | 0 => Side0Moment2.expected0
  | 1 => Side0Moment2.expected1
  | 2 => Side0Moment2.expected2
  | 3 => Side0Moment2.expected3
  | 4 => Side0Moment2.expected4
  | 5 => Side0Moment2.expected5
  | _ => []
theorem Side0Moment2.allRows :
    ∀ k ≤ 5, ∃ D : Deck, cohort 8 k (restore D) = cohort 8 k LagTri8.W ∧
      Certifies 8 (5-k) false 2 (8-k) D (Side0Moment2.rows k) := by
  intro k hk
  interval_cases k
  · exact ⟨input0,Eq.trans WideCohort8.exact0 (Eq.symm LagTri8.cohort0),Side0Moment2.exact0⟩
  · exact ⟨input1,Eq.trans WideCohort8.exact1 (Eq.symm LagTri8.cohort1),Side0Moment2.exact1⟩
  · exact ⟨input2,Eq.trans WideCohort8.exact2 (Eq.symm LagTri8.cohort2),Side0Moment2.exact2⟩
  · exact ⟨input3,Eq.trans WideCohort8.exact3 (Eq.symm LagTri8.cohort3),Side0Moment2.exact3⟩
  · exact ⟨input4,Eq.trans WideCohort8.exact4 (Eq.symm LagTri8.cohort4),Side0Moment2.exact4⟩
  · exact ⟨input5,Eq.trans WideCohort8.exact5 (Eq.symm LagTri8.cohort5),Side0Moment2.exact5⟩

def Side1Moment2.rows : ℕ → Rows
  | 0 => Side1Moment2.expected0
  | 1 => Side1Moment2.expected1
  | 2 => Side1Moment2.expected2
  | 3 => Side1Moment2.expected3
  | 4 => Side1Moment2.expected4
  | 5 => Side1Moment2.expected5
  | _ => []
theorem Side1Moment2.allRows :
    ∀ k ≤ 5, ∃ D : Deck, cohort 8 k (restore D) = cohort 8 k LagTri8.W ∧
      Certifies 8 (5-k) true 2 (8-k) D (Side1Moment2.rows k) := by
  intro k hk
  interval_cases k
  · exact ⟨input0,Eq.trans WideCohort8.exact0 (Eq.symm LagTri8.cohort0),Side1Moment2.exact0⟩
  · exact ⟨input1,Eq.trans WideCohort8.exact1 (Eq.symm LagTri8.cohort1),Side1Moment2.exact1⟩
  · exact ⟨input2,Eq.trans WideCohort8.exact2 (Eq.symm LagTri8.cohort2),Side1Moment2.exact2⟩
  · exact ⟨input3,Eq.trans WideCohort8.exact3 (Eq.symm LagTri8.cohort3),Side1Moment2.exact3⟩
  · exact ⟨input4,Eq.trans WideCohort8.exact4 (Eq.symm LagTri8.cohort4),Side1Moment2.exact4⟩
  · exact ⟨input5,Eq.trans WideCohort8.exact5 (Eq.symm LagTri8.cohort5),Side1Moment2.exact5⟩

def table2 (d : ℕ) := if d ≤ 1 then Side1Moment2.rows else Side0Moment2.rows

theorem ready2 (d : ℕ) :
    ∀ k ≤ 5, ∃ D : Deck, cohort 8 k (restore D) = cohort 8 k LagTri8.W ∧
      Certifies 8 (5-k) (decide (d≤1)) 2 (8-k) D (table2 d k) := by
  by_cases e : d≤1
  · simp only [table2,e,if_true,decide_true]
    exact Side1Moment2.allRows
  · simp only [table2,e,if_false,decide_false]
    exact Side0Moment2.allRows
#print axioms ready2
end WarmCore.Intake.Light.Lag.Horner.WideCohort8
