import Uniform2754ChainRadiusProofJointPropose22
namespace RadiusMini.Card
set_option maxHeartbeats 150000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 300000
def series0 : List Nat := eval% RadiusMini.Propose.terminalWordsList 0
def bill0 (n : Nat) := series0[n]?.getD 0
theorem checkbill0 : ∀ n : Fin 15, fold22 14 (2^928) (decide (12<n.val)) (slots22 0) n.val = bill0 n.val := by decide +kernel
def series1 : List Nat := eval% RadiusMini.Propose.terminalWordsList 1
def bill1 (n : Nat) := series1[n]?.getD 0
theorem checkbill1 : ∀ n : Fin 15, fold22 14 (2^928) (decide (12<n.val)) (slots22 1) n.val = bill1 n.val := by decide +kernel
def series2 : List Nat := eval% RadiusMini.Propose.terminalWordsList 2
def bill2 (n : Nat) := series2[n]?.getD 0
theorem checkbill2 : ∀ n : Fin 15, fold22 14 (2^928) (decide (12<n.val)) (slots22 2) n.val = bill2 n.val := by decide +kernel
def series3 : List Nat := eval% RadiusMini.Propose.terminalWordsList 3
def bill3 (n : Nat) := series3[n]?.getD 0
theorem checkbill3 : ∀ n : Fin 15, fold22 14 (2^928) (decide (12<n.val)) (slots22 3) n.val = bill3 n.val := by decide +kernel
def series5 : List Nat := eval% RadiusMini.Propose.terminalWordsList 5
def bill5 (n : Nat) := series5[n]?.getD 0
theorem checkbill5 : ∀ n : Fin 15, fold22 14 (2^928) (decide (12<n.val)) (slots22 5) n.val = bill5 n.val := by decide +kernel
def series6 : List Nat := eval% RadiusMini.Propose.terminalWordsList 6
def bill6 (n : Nat) := series6[n]?.getD 0
theorem checkbill6 : ∀ n : Fin 15, fold22 14 (2^928) (decide (12<n.val)) (slots22 6) n.val = bill6 n.val := by decide +kernel
def series7 : List Nat := eval% RadiusMini.Propose.terminalWordsList 7
def bill7 (n : Nat) := series7[n]?.getD 0
theorem checkbill7 : ∀ n : Fin 15, fold22 14 (2^928) (decide (12<n.val)) (slots22 7) n.val = bill7 n.val := by decide +kernel
def series9 : List Nat := eval% RadiusMini.Propose.terminalWordsList 9
def bill9 (n : Nat) := series9[n]?.getD 0
theorem checkbill9 : ∀ n : Fin 15, fold22 14 (2^928) (decide (12<n.val)) (slots22 9) n.val = bill9 n.val := by decide +kernel
def series10 : List Nat := eval% RadiusMini.Propose.terminalWordsList 10
def bill10 (n : Nat) := series10[n]?.getD 0
theorem checkbill10 : ∀ n : Fin 15, fold22 14 (2^928) (decide (12<n.val)) (slots22 10) n.val = bill10 n.val := by decide +kernel
def series11 : List Nat := eval% RadiusMini.Propose.terminalWordsList 11
def bill11 (n : Nat) := series11[n]?.getD 0
theorem checkbill11 : ∀ n : Fin 15, fold22 14 (2^928) (decide (12<n.val)) (slots22 11) n.val = bill11 n.val := by decide +kernel
def series12 : List Nat := eval% RadiusMini.Propose.terminalWordsList 12
def bill12 (n : Nat) := series12[n]?.getD 0
theorem checkbill12 : ∀ n : Fin 15, fold22 14 (2^928) (decide (12<n.val)) (slots22 12) n.val = bill12 n.val := by decide +kernel
def series13 : List Nat := eval% RadiusMini.Propose.terminalWordsList 13
def bill13 (n : Nat) := series13[n]?.getD 0
theorem checkbill13 : ∀ n : Fin 15, fold22 14 (2^928) (decide (12<n.val)) (slots22 13) n.val = bill13 n.val := by decide +kernel
def series14 : List Nat := eval% RadiusMini.Propose.terminalWordsList 14
def bill14 (n : Nat) := series14[n]?.getD 0
theorem checkbill14 : ∀ n : Fin 15, fold22 14 (2^928) (decide (12<n.val)) (slots22 14) n.val = bill14 n.val := by decide +kernel
def series15 : List Nat := eval% RadiusMini.Propose.terminalWordsList 15
def bill15 (n : Nat) := series15[n]?.getD 0
theorem checkbill15 : ∀ n : Fin 15, fold22 14 (2^928) (decide (12<n.val)) (slots22 15) n.val = bill15 n.val := by decide +kernel
end RadiusMini.Card
