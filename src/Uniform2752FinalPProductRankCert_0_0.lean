import Uniform2752FinalPProductRankCertEq

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): the chunked kernel certificate `checkShapeSliceC 0 0 0 8 = true`
(shape 0, 0 entrants, center counts 0..8) of `Uniform2752FinalPProductRankCertDefs`.
Statement first. `cornersAt_0_0_x` splits each corner slice into literal pieces (kernel check),
`acc_0_0_i_eq` checks the corner fold piece by piece against literal accumulators, `accum_0_0`
joins them (`List.foldl_append`), and `slice_0_0 : checkShapeSlice 0 0 0 8 = true` (via `checkShapeSliceC_eq`). -/

set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.RankCert

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 64000

def PC_0_0_0_0 : List Corner := ((cornersAt 0 0).drop 0).take 100
noncomputable def C_0_0_0_0 : List Corner := eval% PC_0_0_0_0
def PC_0_0_0_1 : List Corner := ((cornersAt 0 0).drop 100).take 100
noncomputable def C_0_0_0_1 : List Corner := eval% PC_0_0_0_1
def PC_0_0_0_2 : List Corner := ((cornersAt 0 0).drop 200).take 100
noncomputable def C_0_0_0_2 : List Corner := eval% PC_0_0_0_2
def PC_0_0_0_3 : List Corner := ((cornersAt 0 0).drop 300).take 100
noncomputable def C_0_0_0_3 : List Corner := eval% PC_0_0_0_3
def PC_0_0_0_4 : List Corner := ((cornersAt 0 0).drop 400).take 100
noncomputable def C_0_0_0_4 : List Corner := eval% PC_0_0_0_4
def PC_0_0_0_5 : List Corner := ((cornersAt 0 0).drop 500).take 100
noncomputable def C_0_0_0_5 : List Corner := eval% PC_0_0_0_5
theorem cornersAt_0_0_0 : cornersAt 0 0 = C_0_0_0_0 ++ C_0_0_0_1 ++ C_0_0_0_2 ++ C_0_0_0_3 ++ C_0_0_0_4 ++ C_0_0_0_5 := by
  decide +kernel

def PC_0_0_1_0 : List Corner := ((cornersAt 0 1).drop 0).take 100
noncomputable def C_0_0_1_0 : List Corner := eval% PC_0_0_1_0
def PC_0_0_1_1 : List Corner := ((cornersAt 0 1).drop 100).take 100
noncomputable def C_0_0_1_1 : List Corner := eval% PC_0_0_1_1
def PC_0_0_1_2 : List Corner := ((cornersAt 0 1).drop 200).take 100
noncomputable def C_0_0_1_2 : List Corner := eval% PC_0_0_1_2
def PC_0_0_1_3 : List Corner := ((cornersAt 0 1).drop 300).take 100
noncomputable def C_0_0_1_3 : List Corner := eval% PC_0_0_1_3
def PC_0_0_1_4 : List Corner := ((cornersAt 0 1).drop 400).take 100
noncomputable def C_0_0_1_4 : List Corner := eval% PC_0_0_1_4
def PC_0_0_1_5 : List Corner := ((cornersAt 0 1).drop 500).take 100
noncomputable def C_0_0_1_5 : List Corner := eval% PC_0_0_1_5
def PC_0_0_1_6 : List Corner := ((cornersAt 0 1).drop 600).take 100
noncomputable def C_0_0_1_6 : List Corner := eval% PC_0_0_1_6
theorem cornersAt_0_0_1 : cornersAt 0 1 = C_0_0_1_0 ++ C_0_0_1_1 ++ C_0_0_1_2 ++ C_0_0_1_3 ++ C_0_0_1_4 ++ C_0_0_1_5 ++ C_0_0_1_6 := by
  decide +kernel

def PC_0_0_2_0 : List Corner := ((cornersAt 0 2).drop 0).take 100
noncomputable def C_0_0_2_0 : List Corner := eval% PC_0_0_2_0
def PC_0_0_2_1 : List Corner := ((cornersAt 0 2).drop 100).take 100
noncomputable def C_0_0_2_1 : List Corner := eval% PC_0_0_2_1
def PC_0_0_2_2 : List Corner := ((cornersAt 0 2).drop 200).take 100
noncomputable def C_0_0_2_2 : List Corner := eval% PC_0_0_2_2
def PC_0_0_2_3 : List Corner := ((cornersAt 0 2).drop 300).take 100
noncomputable def C_0_0_2_3 : List Corner := eval% PC_0_0_2_3
def PC_0_0_2_4 : List Corner := ((cornersAt 0 2).drop 400).take 100
noncomputable def C_0_0_2_4 : List Corner := eval% PC_0_0_2_4
def PC_0_0_2_5 : List Corner := ((cornersAt 0 2).drop 500).take 100
noncomputable def C_0_0_2_5 : List Corner := eval% PC_0_0_2_5
def PC_0_0_2_6 : List Corner := ((cornersAt 0 2).drop 600).take 100
noncomputable def C_0_0_2_6 : List Corner := eval% PC_0_0_2_6
theorem cornersAt_0_0_2 : cornersAt 0 2 = C_0_0_2_0 ++ C_0_0_2_1 ++ C_0_0_2_2 ++ C_0_0_2_3 ++ C_0_0_2_4 ++ C_0_0_2_5 ++ C_0_0_2_6 := by
  decide +kernel

def PC_0_0_3_0 : List Corner := ((cornersAt 0 3).drop 0).take 100
noncomputable def C_0_0_3_0 : List Corner := eval% PC_0_0_3_0
def PC_0_0_3_1 : List Corner := ((cornersAt 0 3).drop 100).take 100
noncomputable def C_0_0_3_1 : List Corner := eval% PC_0_0_3_1
def PC_0_0_3_2 : List Corner := ((cornersAt 0 3).drop 200).take 100
noncomputable def C_0_0_3_2 : List Corner := eval% PC_0_0_3_2
def PC_0_0_3_3 : List Corner := ((cornersAt 0 3).drop 300).take 100
noncomputable def C_0_0_3_3 : List Corner := eval% PC_0_0_3_3
def PC_0_0_3_4 : List Corner := ((cornersAt 0 3).drop 400).take 100
noncomputable def C_0_0_3_4 : List Corner := eval% PC_0_0_3_4
def PC_0_0_3_5 : List Corner := ((cornersAt 0 3).drop 500).take 100
noncomputable def C_0_0_3_5 : List Corner := eval% PC_0_0_3_5
def PC_0_0_3_6 : List Corner := ((cornersAt 0 3).drop 600).take 100
noncomputable def C_0_0_3_6 : List Corner := eval% PC_0_0_3_6
theorem cornersAt_0_0_3 : cornersAt 0 3 = C_0_0_3_0 ++ C_0_0_3_1 ++ C_0_0_3_2 ++ C_0_0_3_3 ++ C_0_0_3_4 ++ C_0_0_3_5 ++ C_0_0_3_6 := by
  decide +kernel

def PC_0_0_4_0 : List Corner := ((cornersAt 0 4).drop 0).take 100
noncomputable def C_0_0_4_0 : List Corner := eval% PC_0_0_4_0
def PC_0_0_4_1 : List Corner := ((cornersAt 0 4).drop 100).take 100
noncomputable def C_0_0_4_1 : List Corner := eval% PC_0_0_4_1
def PC_0_0_4_2 : List Corner := ((cornersAt 0 4).drop 200).take 100
noncomputable def C_0_0_4_2 : List Corner := eval% PC_0_0_4_2
def PC_0_0_4_3 : List Corner := ((cornersAt 0 4).drop 300).take 100
noncomputable def C_0_0_4_3 : List Corner := eval% PC_0_0_4_3
def PC_0_0_4_4 : List Corner := ((cornersAt 0 4).drop 400).take 100
noncomputable def C_0_0_4_4 : List Corner := eval% PC_0_0_4_4
def PC_0_0_4_5 : List Corner := ((cornersAt 0 4).drop 500).take 100
noncomputable def C_0_0_4_5 : List Corner := eval% PC_0_0_4_5
def PC_0_0_4_6 : List Corner := ((cornersAt 0 4).drop 600).take 100
noncomputable def C_0_0_4_6 : List Corner := eval% PC_0_0_4_6
theorem cornersAt_0_0_4 : cornersAt 0 4 = C_0_0_4_0 ++ C_0_0_4_1 ++ C_0_0_4_2 ++ C_0_0_4_3 ++ C_0_0_4_4 ++ C_0_0_4_5 ++ C_0_0_4_6 := by
  decide +kernel

def PC_0_0_5_0 : List Corner := ((cornersAt 0 5).drop 0).take 100
noncomputable def C_0_0_5_0 : List Corner := eval% PC_0_0_5_0
def PC_0_0_5_1 : List Corner := ((cornersAt 0 5).drop 100).take 100
noncomputable def C_0_0_5_1 : List Corner := eval% PC_0_0_5_1
def PC_0_0_5_2 : List Corner := ((cornersAt 0 5).drop 200).take 100
noncomputable def C_0_0_5_2 : List Corner := eval% PC_0_0_5_2
def PC_0_0_5_3 : List Corner := ((cornersAt 0 5).drop 300).take 100
noncomputable def C_0_0_5_3 : List Corner := eval% PC_0_0_5_3
def PC_0_0_5_4 : List Corner := ((cornersAt 0 5).drop 400).take 100
noncomputable def C_0_0_5_4 : List Corner := eval% PC_0_0_5_4
def PC_0_0_5_5 : List Corner := ((cornersAt 0 5).drop 500).take 100
noncomputable def C_0_0_5_5 : List Corner := eval% PC_0_0_5_5
def PC_0_0_5_6 : List Corner := ((cornersAt 0 5).drop 600).take 100
noncomputable def C_0_0_5_6 : List Corner := eval% PC_0_0_5_6
theorem cornersAt_0_0_5 : cornersAt 0 5 = C_0_0_5_0 ++ C_0_0_5_1 ++ C_0_0_5_2 ++ C_0_0_5_3 ++ C_0_0_5_4 ++ C_0_0_5_5 ++ C_0_0_5_6 := by
  decide +kernel

def PC_0_0_6_0 : List Corner := ((cornersAt 0 6).drop 0).take 100
noncomputable def C_0_0_6_0 : List Corner := eval% PC_0_0_6_0
def PC_0_0_6_1 : List Corner := ((cornersAt 0 6).drop 100).take 100
noncomputable def C_0_0_6_1 : List Corner := eval% PC_0_0_6_1
def PC_0_0_6_2 : List Corner := ((cornersAt 0 6).drop 200).take 100
noncomputable def C_0_0_6_2 : List Corner := eval% PC_0_0_6_2
def PC_0_0_6_3 : List Corner := ((cornersAt 0 6).drop 300).take 100
noncomputable def C_0_0_6_3 : List Corner := eval% PC_0_0_6_3
def PC_0_0_6_4 : List Corner := ((cornersAt 0 6).drop 400).take 100
noncomputable def C_0_0_6_4 : List Corner := eval% PC_0_0_6_4
def PC_0_0_6_5 : List Corner := ((cornersAt 0 6).drop 500).take 100
noncomputable def C_0_0_6_5 : List Corner := eval% PC_0_0_6_5
theorem cornersAt_0_0_6 : cornersAt 0 6 = C_0_0_6_0 ++ C_0_0_6_1 ++ C_0_0_6_2 ++ C_0_0_6_3 ++ C_0_0_6_4 ++ C_0_0_6_5 := by
  decide +kernel

def PC_0_0_7_0 : List Corner := ((cornersAt 0 7).drop 0).take 100
noncomputable def C_0_0_7_0 : List Corner := eval% PC_0_0_7_0
def PC_0_0_7_1 : List Corner := ((cornersAt 0 7).drop 100).take 100
noncomputable def C_0_0_7_1 : List Corner := eval% PC_0_0_7_1
def PC_0_0_7_2 : List Corner := ((cornersAt 0 7).drop 200).take 100
noncomputable def C_0_0_7_2 : List Corner := eval% PC_0_0_7_2
def PC_0_0_7_3 : List Corner := ((cornersAt 0 7).drop 300).take 100
noncomputable def C_0_0_7_3 : List Corner := eval% PC_0_0_7_3
def PC_0_0_7_4 : List Corner := ((cornersAt 0 7).drop 400).take 100
noncomputable def C_0_0_7_4 : List Corner := eval% PC_0_0_7_4
def PC_0_0_7_5 : List Corner := ((cornersAt 0 7).drop 500).take 100
noncomputable def C_0_0_7_5 : List Corner := eval% PC_0_0_7_5
theorem cornersAt_0_0_7 : cornersAt 0 7 = C_0_0_7_0 ++ C_0_0_7_1 ++ C_0_0_7_2 ++ C_0_0_7_3 ++ C_0_0_7_4 ++ C_0_0_7_5 := by
  decide +kernel

def PC_0_0_8_0 : List Corner := ((cornersAt 0 8).drop 0).take 100
noncomputable def C_0_0_8_0 : List Corner := eval% PC_0_0_8_0
def PC_0_0_8_1 : List Corner := ((cornersAt 0 8).drop 100).take 100
noncomputable def C_0_0_8_1 : List Corner := eval% PC_0_0_8_1
def PC_0_0_8_2 : List Corner := ((cornersAt 0 8).drop 200).take 100
noncomputable def C_0_0_8_2 : List Corner := eval% PC_0_0_8_2
def PC_0_0_8_3 : List Corner := ((cornersAt 0 8).drop 300).take 100
noncomputable def C_0_0_8_3 : List Corner := eval% PC_0_0_8_3
def PC_0_0_8_4 : List Corner := ((cornersAt 0 8).drop 400).take 100
noncomputable def C_0_0_8_4 : List Corner := eval% PC_0_0_8_4
def PC_0_0_8_5 : List Corner := ((cornersAt 0 8).drop 500).take 100
noncomputable def C_0_0_8_5 : List Corner := eval% PC_0_0_8_5
theorem cornersAt_0_0_8 : cornersAt 0 8 = C_0_0_8_0 ++ C_0_0_8_1 ++ C_0_0_8_2 ++ C_0_0_8_3 ++ C_0_0_8_4 ++ C_0_0_8_5 := by
  decide +kernel

def PA_0_0_1 : List (List PolyAB) × List (List PolyAB) :=
  PC_0_0_0_0.foldl (accumStep 0 0 0 8) (accumInit 0 0 0 8)
noncomputable def A_0_0_1 : List (List PolyAB) × List (List PolyAB) := eval% PA_0_0_1
theorem A_0_0_1_eq : C_0_0_0_0.foldl (accumStep 0 0 0 8) (accumInit 0 0 0 8) = A_0_0_1 := by decide +kernel

def PA_0_0_2 : List (List PolyAB) × List (List PolyAB) :=
  PC_0_0_0_1.foldl (accumStep 0 0 0 8) PA_0_0_1
noncomputable def A_0_0_2 : List (List PolyAB) × List (List PolyAB) := eval% PA_0_0_2
theorem A_0_0_2_eq : C_0_0_0_1.foldl (accumStep 0 0 0 8) A_0_0_1 = A_0_0_2 := by decide +kernel

def PA_0_0_3 : List (List PolyAB) × List (List PolyAB) :=
  PC_0_0_0_2.foldl (accumStep 0 0 0 8) PA_0_0_2
noncomputable def A_0_0_3 : List (List PolyAB) × List (List PolyAB) := eval% PA_0_0_3
theorem A_0_0_3_eq : C_0_0_0_2.foldl (accumStep 0 0 0 8) A_0_0_2 = A_0_0_3 := by decide +kernel

def PA_0_0_4 : List (List PolyAB) × List (List PolyAB) :=
  PC_0_0_0_3.foldl (accumStep 0 0 0 8) PA_0_0_3
noncomputable def A_0_0_4 : List (List PolyAB) × List (List PolyAB) := eval% PA_0_0_4
theorem A_0_0_4_eq : C_0_0_0_3.foldl (accumStep 0 0 0 8) A_0_0_3 = A_0_0_4 := by decide +kernel

def PA_0_0_5 : List (List PolyAB) × List (List PolyAB) :=
  PC_0_0_0_4.foldl (accumStep 0 0 0 8) PA_0_0_4
noncomputable def A_0_0_5 : List (List PolyAB) × List (List PolyAB) := eval% PA_0_0_5
theorem A_0_0_5_eq : C_0_0_0_4.foldl (accumStep 0 0 0 8) A_0_0_4 = A_0_0_5 := by decide +kernel

def PA_0_0_6 : List (List PolyAB) × List (List PolyAB) :=
  PC_0_0_0_5.foldl (accumStep 0 0 0 8) PA_0_0_5
noncomputable def A_0_0_6 : List (List PolyAB) × List (List PolyAB) := eval% PA_0_0_6
theorem A_0_0_6_eq : C_0_0_0_5.foldl (accumStep 0 0 0 8) A_0_0_5 = A_0_0_6 := by decide +kernel

def PA_0_0_7 : List (List PolyAB) × List (List PolyAB) :=
  PC_0_0_1_0.foldl (accumStep 0 0 0 8) PA_0_0_6
noncomputable def A_0_0_7 : List (List PolyAB) × List (List PolyAB) := eval% PA_0_0_7
theorem A_0_0_7_eq : C_0_0_1_0.foldl (accumStep 0 0 0 8) A_0_0_6 = A_0_0_7 := by decide +kernel

def PA_0_0_8 : List (List PolyAB) × List (List PolyAB) :=
  PC_0_0_1_1.foldl (accumStep 0 0 0 8) PA_0_0_7
noncomputable def A_0_0_8 : List (List PolyAB) × List (List PolyAB) := eval% PA_0_0_8
theorem A_0_0_8_eq : C_0_0_1_1.foldl (accumStep 0 0 0 8) A_0_0_7 = A_0_0_8 := by decide +kernel

def PA_0_0_9 : List (List PolyAB) × List (List PolyAB) :=
  PC_0_0_1_2.foldl (accumStep 0 0 0 8) PA_0_0_8
noncomputable def A_0_0_9 : List (List PolyAB) × List (List PolyAB) := eval% PA_0_0_9
theorem A_0_0_9_eq : C_0_0_1_2.foldl (accumStep 0 0 0 8) A_0_0_8 = A_0_0_9 := by decide +kernel

def PA_0_0_10 : List (List PolyAB) × List (List PolyAB) :=
  PC_0_0_1_3.foldl (accumStep 0 0 0 8) PA_0_0_9
noncomputable def A_0_0_10 : List (List PolyAB) × List (List PolyAB) := eval% PA_0_0_10
theorem A_0_0_10_eq : C_0_0_1_3.foldl (accumStep 0 0 0 8) A_0_0_9 = A_0_0_10 := by decide +kernel

def PA_0_0_11 : List (List PolyAB) × List (List PolyAB) :=
  PC_0_0_1_4.foldl (accumStep 0 0 0 8) PA_0_0_10
noncomputable def A_0_0_11 : List (List PolyAB) × List (List PolyAB) := eval% PA_0_0_11
theorem A_0_0_11_eq : C_0_0_1_4.foldl (accumStep 0 0 0 8) A_0_0_10 = A_0_0_11 := by decide +kernel

def PA_0_0_12 : List (List PolyAB) × List (List PolyAB) :=
  PC_0_0_1_5.foldl (accumStep 0 0 0 8) PA_0_0_11
noncomputable def A_0_0_12 : List (List PolyAB) × List (List PolyAB) := eval% PA_0_0_12
theorem A_0_0_12_eq : C_0_0_1_5.foldl (accumStep 0 0 0 8) A_0_0_11 = A_0_0_12 := by decide +kernel

def PA_0_0_13 : List (List PolyAB) × List (List PolyAB) :=
  PC_0_0_1_6.foldl (accumStep 0 0 0 8) PA_0_0_12
noncomputable def A_0_0_13 : List (List PolyAB) × List (List PolyAB) := eval% PA_0_0_13
theorem A_0_0_13_eq : C_0_0_1_6.foldl (accumStep 0 0 0 8) A_0_0_12 = A_0_0_13 := by decide +kernel

def PA_0_0_14 : List (List PolyAB) × List (List PolyAB) :=
  PC_0_0_2_0.foldl (accumStep 0 0 0 8) PA_0_0_13
noncomputable def A_0_0_14 : List (List PolyAB) × List (List PolyAB) := eval% PA_0_0_14
theorem A_0_0_14_eq : C_0_0_2_0.foldl (accumStep 0 0 0 8) A_0_0_13 = A_0_0_14 := by decide +kernel

def PA_0_0_15 : List (List PolyAB) × List (List PolyAB) :=
  PC_0_0_2_1.foldl (accumStep 0 0 0 8) PA_0_0_14
noncomputable def A_0_0_15 : List (List PolyAB) × List (List PolyAB) := eval% PA_0_0_15
theorem A_0_0_15_eq : C_0_0_2_1.foldl (accumStep 0 0 0 8) A_0_0_14 = A_0_0_15 := by decide +kernel

def PA_0_0_16 : List (List PolyAB) × List (List PolyAB) :=
  PC_0_0_2_2.foldl (accumStep 0 0 0 8) PA_0_0_15
noncomputable def A_0_0_16 : List (List PolyAB) × List (List PolyAB) := eval% PA_0_0_16
theorem A_0_0_16_eq : C_0_0_2_2.foldl (accumStep 0 0 0 8) A_0_0_15 = A_0_0_16 := by decide +kernel

def PA_0_0_17 : List (List PolyAB) × List (List PolyAB) :=
  PC_0_0_2_3.foldl (accumStep 0 0 0 8) PA_0_0_16
noncomputable def A_0_0_17 : List (List PolyAB) × List (List PolyAB) := eval% PA_0_0_17
theorem A_0_0_17_eq : C_0_0_2_3.foldl (accumStep 0 0 0 8) A_0_0_16 = A_0_0_17 := by decide +kernel

def PA_0_0_18 : List (List PolyAB) × List (List PolyAB) :=
  PC_0_0_2_4.foldl (accumStep 0 0 0 8) PA_0_0_17
noncomputable def A_0_0_18 : List (List PolyAB) × List (List PolyAB) := eval% PA_0_0_18
theorem A_0_0_18_eq : C_0_0_2_4.foldl (accumStep 0 0 0 8) A_0_0_17 = A_0_0_18 := by decide +kernel

def PA_0_0_19 : List (List PolyAB) × List (List PolyAB) :=
  PC_0_0_2_5.foldl (accumStep 0 0 0 8) PA_0_0_18
noncomputable def A_0_0_19 : List (List PolyAB) × List (List PolyAB) := eval% PA_0_0_19
theorem A_0_0_19_eq : C_0_0_2_5.foldl (accumStep 0 0 0 8) A_0_0_18 = A_0_0_19 := by decide +kernel

def PA_0_0_20 : List (List PolyAB) × List (List PolyAB) :=
  PC_0_0_2_6.foldl (accumStep 0 0 0 8) PA_0_0_19
noncomputable def A_0_0_20 : List (List PolyAB) × List (List PolyAB) := eval% PA_0_0_20
theorem A_0_0_20_eq : C_0_0_2_6.foldl (accumStep 0 0 0 8) A_0_0_19 = A_0_0_20 := by decide +kernel

def PA_0_0_21 : List (List PolyAB) × List (List PolyAB) :=
  PC_0_0_3_0.foldl (accumStep 0 0 0 8) PA_0_0_20
noncomputable def A_0_0_21 : List (List PolyAB) × List (List PolyAB) := eval% PA_0_0_21
theorem A_0_0_21_eq : C_0_0_3_0.foldl (accumStep 0 0 0 8) A_0_0_20 = A_0_0_21 := by decide +kernel

def PA_0_0_22 : List (List PolyAB) × List (List PolyAB) :=
  PC_0_0_3_1.foldl (accumStep 0 0 0 8) PA_0_0_21
noncomputable def A_0_0_22 : List (List PolyAB) × List (List PolyAB) := eval% PA_0_0_22
theorem A_0_0_22_eq : C_0_0_3_1.foldl (accumStep 0 0 0 8) A_0_0_21 = A_0_0_22 := by decide +kernel

def PA_0_0_23 : List (List PolyAB) × List (List PolyAB) :=
  PC_0_0_3_2.foldl (accumStep 0 0 0 8) PA_0_0_22
noncomputable def A_0_0_23 : List (List PolyAB) × List (List PolyAB) := eval% PA_0_0_23
theorem A_0_0_23_eq : C_0_0_3_2.foldl (accumStep 0 0 0 8) A_0_0_22 = A_0_0_23 := by decide +kernel

def PA_0_0_24 : List (List PolyAB) × List (List PolyAB) :=
  PC_0_0_3_3.foldl (accumStep 0 0 0 8) PA_0_0_23
noncomputable def A_0_0_24 : List (List PolyAB) × List (List PolyAB) := eval% PA_0_0_24
theorem A_0_0_24_eq : C_0_0_3_3.foldl (accumStep 0 0 0 8) A_0_0_23 = A_0_0_24 := by decide +kernel

def PA_0_0_25 : List (List PolyAB) × List (List PolyAB) :=
  PC_0_0_3_4.foldl (accumStep 0 0 0 8) PA_0_0_24
noncomputable def A_0_0_25 : List (List PolyAB) × List (List PolyAB) := eval% PA_0_0_25
theorem A_0_0_25_eq : C_0_0_3_4.foldl (accumStep 0 0 0 8) A_0_0_24 = A_0_0_25 := by decide +kernel

def PA_0_0_26 : List (List PolyAB) × List (List PolyAB) :=
  PC_0_0_3_5.foldl (accumStep 0 0 0 8) PA_0_0_25
noncomputable def A_0_0_26 : List (List PolyAB) × List (List PolyAB) := eval% PA_0_0_26
theorem A_0_0_26_eq : C_0_0_3_5.foldl (accumStep 0 0 0 8) A_0_0_25 = A_0_0_26 := by decide +kernel

def PA_0_0_27 : List (List PolyAB) × List (List PolyAB) :=
  PC_0_0_3_6.foldl (accumStep 0 0 0 8) PA_0_0_26
noncomputable def A_0_0_27 : List (List PolyAB) × List (List PolyAB) := eval% PA_0_0_27
theorem A_0_0_27_eq : C_0_0_3_6.foldl (accumStep 0 0 0 8) A_0_0_26 = A_0_0_27 := by decide +kernel

def PA_0_0_28 : List (List PolyAB) × List (List PolyAB) :=
  PC_0_0_4_0.foldl (accumStep 0 0 0 8) PA_0_0_27
noncomputable def A_0_0_28 : List (List PolyAB) × List (List PolyAB) := eval% PA_0_0_28
theorem A_0_0_28_eq : C_0_0_4_0.foldl (accumStep 0 0 0 8) A_0_0_27 = A_0_0_28 := by decide +kernel

def PA_0_0_29 : List (List PolyAB) × List (List PolyAB) :=
  PC_0_0_4_1.foldl (accumStep 0 0 0 8) PA_0_0_28
noncomputable def A_0_0_29 : List (List PolyAB) × List (List PolyAB) := eval% PA_0_0_29
theorem A_0_0_29_eq : C_0_0_4_1.foldl (accumStep 0 0 0 8) A_0_0_28 = A_0_0_29 := by decide +kernel

def PA_0_0_30 : List (List PolyAB) × List (List PolyAB) :=
  PC_0_0_4_2.foldl (accumStep 0 0 0 8) PA_0_0_29
noncomputable def A_0_0_30 : List (List PolyAB) × List (List PolyAB) := eval% PA_0_0_30
theorem A_0_0_30_eq : C_0_0_4_2.foldl (accumStep 0 0 0 8) A_0_0_29 = A_0_0_30 := by decide +kernel

def PA_0_0_31 : List (List PolyAB) × List (List PolyAB) :=
  PC_0_0_4_3.foldl (accumStep 0 0 0 8) PA_0_0_30
noncomputable def A_0_0_31 : List (List PolyAB) × List (List PolyAB) := eval% PA_0_0_31
theorem A_0_0_31_eq : C_0_0_4_3.foldl (accumStep 0 0 0 8) A_0_0_30 = A_0_0_31 := by decide +kernel

def PA_0_0_32 : List (List PolyAB) × List (List PolyAB) :=
  PC_0_0_4_4.foldl (accumStep 0 0 0 8) PA_0_0_31
noncomputable def A_0_0_32 : List (List PolyAB) × List (List PolyAB) := eval% PA_0_0_32
theorem A_0_0_32_eq : C_0_0_4_4.foldl (accumStep 0 0 0 8) A_0_0_31 = A_0_0_32 := by decide +kernel

def PA_0_0_33 : List (List PolyAB) × List (List PolyAB) :=
  PC_0_0_4_5.foldl (accumStep 0 0 0 8) PA_0_0_32
noncomputable def A_0_0_33 : List (List PolyAB) × List (List PolyAB) := eval% PA_0_0_33
theorem A_0_0_33_eq : C_0_0_4_5.foldl (accumStep 0 0 0 8) A_0_0_32 = A_0_0_33 := by decide +kernel

def PA_0_0_34 : List (List PolyAB) × List (List PolyAB) :=
  PC_0_0_4_6.foldl (accumStep 0 0 0 8) PA_0_0_33
noncomputable def A_0_0_34 : List (List PolyAB) × List (List PolyAB) := eval% PA_0_0_34
theorem A_0_0_34_eq : C_0_0_4_6.foldl (accumStep 0 0 0 8) A_0_0_33 = A_0_0_34 := by decide +kernel

def PA_0_0_35 : List (List PolyAB) × List (List PolyAB) :=
  PC_0_0_5_0.foldl (accumStep 0 0 0 8) PA_0_0_34
noncomputable def A_0_0_35 : List (List PolyAB) × List (List PolyAB) := eval% PA_0_0_35
theorem A_0_0_35_eq : C_0_0_5_0.foldl (accumStep 0 0 0 8) A_0_0_34 = A_0_0_35 := by decide +kernel

def PA_0_0_36 : List (List PolyAB) × List (List PolyAB) :=
  PC_0_0_5_1.foldl (accumStep 0 0 0 8) PA_0_0_35
noncomputable def A_0_0_36 : List (List PolyAB) × List (List PolyAB) := eval% PA_0_0_36
theorem A_0_0_36_eq : C_0_0_5_1.foldl (accumStep 0 0 0 8) A_0_0_35 = A_0_0_36 := by decide +kernel

def PA_0_0_37 : List (List PolyAB) × List (List PolyAB) :=
  PC_0_0_5_2.foldl (accumStep 0 0 0 8) PA_0_0_36
noncomputable def A_0_0_37 : List (List PolyAB) × List (List PolyAB) := eval% PA_0_0_37
theorem A_0_0_37_eq : C_0_0_5_2.foldl (accumStep 0 0 0 8) A_0_0_36 = A_0_0_37 := by decide +kernel

def PA_0_0_38 : List (List PolyAB) × List (List PolyAB) :=
  PC_0_0_5_3.foldl (accumStep 0 0 0 8) PA_0_0_37
noncomputable def A_0_0_38 : List (List PolyAB) × List (List PolyAB) := eval% PA_0_0_38
theorem A_0_0_38_eq : C_0_0_5_3.foldl (accumStep 0 0 0 8) A_0_0_37 = A_0_0_38 := by decide +kernel

def PA_0_0_39 : List (List PolyAB) × List (List PolyAB) :=
  PC_0_0_5_4.foldl (accumStep 0 0 0 8) PA_0_0_38
noncomputable def A_0_0_39 : List (List PolyAB) × List (List PolyAB) := eval% PA_0_0_39
theorem A_0_0_39_eq : C_0_0_5_4.foldl (accumStep 0 0 0 8) A_0_0_38 = A_0_0_39 := by decide +kernel

def PA_0_0_40 : List (List PolyAB) × List (List PolyAB) :=
  PC_0_0_5_5.foldl (accumStep 0 0 0 8) PA_0_0_39
noncomputable def A_0_0_40 : List (List PolyAB) × List (List PolyAB) := eval% PA_0_0_40
theorem A_0_0_40_eq : C_0_0_5_5.foldl (accumStep 0 0 0 8) A_0_0_39 = A_0_0_40 := by decide +kernel

def PA_0_0_41 : List (List PolyAB) × List (List PolyAB) :=
  PC_0_0_5_6.foldl (accumStep 0 0 0 8) PA_0_0_40
noncomputable def A_0_0_41 : List (List PolyAB) × List (List PolyAB) := eval% PA_0_0_41
theorem A_0_0_41_eq : C_0_0_5_6.foldl (accumStep 0 0 0 8) A_0_0_40 = A_0_0_41 := by decide +kernel

def PA_0_0_42 : List (List PolyAB) × List (List PolyAB) :=
  PC_0_0_6_0.foldl (accumStep 0 0 0 8) PA_0_0_41
noncomputable def A_0_0_42 : List (List PolyAB) × List (List PolyAB) := eval% PA_0_0_42
theorem A_0_0_42_eq : C_0_0_6_0.foldl (accumStep 0 0 0 8) A_0_0_41 = A_0_0_42 := by decide +kernel

def PA_0_0_43 : List (List PolyAB) × List (List PolyAB) :=
  PC_0_0_6_1.foldl (accumStep 0 0 0 8) PA_0_0_42
noncomputable def A_0_0_43 : List (List PolyAB) × List (List PolyAB) := eval% PA_0_0_43
theorem A_0_0_43_eq : C_0_0_6_1.foldl (accumStep 0 0 0 8) A_0_0_42 = A_0_0_43 := by decide +kernel

def PA_0_0_44 : List (List PolyAB) × List (List PolyAB) :=
  PC_0_0_6_2.foldl (accumStep 0 0 0 8) PA_0_0_43
noncomputable def A_0_0_44 : List (List PolyAB) × List (List PolyAB) := eval% PA_0_0_44
theorem A_0_0_44_eq : C_0_0_6_2.foldl (accumStep 0 0 0 8) A_0_0_43 = A_0_0_44 := by decide +kernel

def PA_0_0_45 : List (List PolyAB) × List (List PolyAB) :=
  PC_0_0_6_3.foldl (accumStep 0 0 0 8) PA_0_0_44
noncomputable def A_0_0_45 : List (List PolyAB) × List (List PolyAB) := eval% PA_0_0_45
theorem A_0_0_45_eq : C_0_0_6_3.foldl (accumStep 0 0 0 8) A_0_0_44 = A_0_0_45 := by decide +kernel

def PA_0_0_46 : List (List PolyAB) × List (List PolyAB) :=
  PC_0_0_6_4.foldl (accumStep 0 0 0 8) PA_0_0_45
noncomputable def A_0_0_46 : List (List PolyAB) × List (List PolyAB) := eval% PA_0_0_46
theorem A_0_0_46_eq : C_0_0_6_4.foldl (accumStep 0 0 0 8) A_0_0_45 = A_0_0_46 := by decide +kernel

def PA_0_0_47 : List (List PolyAB) × List (List PolyAB) :=
  PC_0_0_6_5.foldl (accumStep 0 0 0 8) PA_0_0_46
noncomputable def A_0_0_47 : List (List PolyAB) × List (List PolyAB) := eval% PA_0_0_47
theorem A_0_0_47_eq : C_0_0_6_5.foldl (accumStep 0 0 0 8) A_0_0_46 = A_0_0_47 := by decide +kernel

def PA_0_0_48 : List (List PolyAB) × List (List PolyAB) :=
  PC_0_0_7_0.foldl (accumStep 0 0 0 8) PA_0_0_47
noncomputable def A_0_0_48 : List (List PolyAB) × List (List PolyAB) := eval% PA_0_0_48
theorem A_0_0_48_eq : C_0_0_7_0.foldl (accumStep 0 0 0 8) A_0_0_47 = A_0_0_48 := by decide +kernel

def PA_0_0_49 : List (List PolyAB) × List (List PolyAB) :=
  PC_0_0_7_1.foldl (accumStep 0 0 0 8) PA_0_0_48
noncomputable def A_0_0_49 : List (List PolyAB) × List (List PolyAB) := eval% PA_0_0_49
theorem A_0_0_49_eq : C_0_0_7_1.foldl (accumStep 0 0 0 8) A_0_0_48 = A_0_0_49 := by decide +kernel

def PA_0_0_50 : List (List PolyAB) × List (List PolyAB) :=
  PC_0_0_7_2.foldl (accumStep 0 0 0 8) PA_0_0_49
noncomputable def A_0_0_50 : List (List PolyAB) × List (List PolyAB) := eval% PA_0_0_50
theorem A_0_0_50_eq : C_0_0_7_2.foldl (accumStep 0 0 0 8) A_0_0_49 = A_0_0_50 := by decide +kernel

def PA_0_0_51 : List (List PolyAB) × List (List PolyAB) :=
  PC_0_0_7_3.foldl (accumStep 0 0 0 8) PA_0_0_50
noncomputable def A_0_0_51 : List (List PolyAB) × List (List PolyAB) := eval% PA_0_0_51
theorem A_0_0_51_eq : C_0_0_7_3.foldl (accumStep 0 0 0 8) A_0_0_50 = A_0_0_51 := by decide +kernel

def PA_0_0_52 : List (List PolyAB) × List (List PolyAB) :=
  PC_0_0_7_4.foldl (accumStep 0 0 0 8) PA_0_0_51
noncomputable def A_0_0_52 : List (List PolyAB) × List (List PolyAB) := eval% PA_0_0_52
theorem A_0_0_52_eq : C_0_0_7_4.foldl (accumStep 0 0 0 8) A_0_0_51 = A_0_0_52 := by decide +kernel

def PA_0_0_53 : List (List PolyAB) × List (List PolyAB) :=
  PC_0_0_7_5.foldl (accumStep 0 0 0 8) PA_0_0_52
noncomputable def A_0_0_53 : List (List PolyAB) × List (List PolyAB) := eval% PA_0_0_53
theorem A_0_0_53_eq : C_0_0_7_5.foldl (accumStep 0 0 0 8) A_0_0_52 = A_0_0_53 := by decide +kernel

def PA_0_0_54 : List (List PolyAB) × List (List PolyAB) :=
  PC_0_0_8_0.foldl (accumStep 0 0 0 8) PA_0_0_53
noncomputable def A_0_0_54 : List (List PolyAB) × List (List PolyAB) := eval% PA_0_0_54
theorem A_0_0_54_eq : C_0_0_8_0.foldl (accumStep 0 0 0 8) A_0_0_53 = A_0_0_54 := by decide +kernel

def PA_0_0_55 : List (List PolyAB) × List (List PolyAB) :=
  PC_0_0_8_1.foldl (accumStep 0 0 0 8) PA_0_0_54
noncomputable def A_0_0_55 : List (List PolyAB) × List (List PolyAB) := eval% PA_0_0_55
theorem A_0_0_55_eq : C_0_0_8_1.foldl (accumStep 0 0 0 8) A_0_0_54 = A_0_0_55 := by decide +kernel

def PA_0_0_56 : List (List PolyAB) × List (List PolyAB) :=
  PC_0_0_8_2.foldl (accumStep 0 0 0 8) PA_0_0_55
noncomputable def A_0_0_56 : List (List PolyAB) × List (List PolyAB) := eval% PA_0_0_56
theorem A_0_0_56_eq : C_0_0_8_2.foldl (accumStep 0 0 0 8) A_0_0_55 = A_0_0_56 := by decide +kernel

def PA_0_0_57 : List (List PolyAB) × List (List PolyAB) :=
  PC_0_0_8_3.foldl (accumStep 0 0 0 8) PA_0_0_56
noncomputable def A_0_0_57 : List (List PolyAB) × List (List PolyAB) := eval% PA_0_0_57
theorem A_0_0_57_eq : C_0_0_8_3.foldl (accumStep 0 0 0 8) A_0_0_56 = A_0_0_57 := by decide +kernel

def PA_0_0_58 : List (List PolyAB) × List (List PolyAB) :=
  PC_0_0_8_4.foldl (accumStep 0 0 0 8) PA_0_0_57
noncomputable def A_0_0_58 : List (List PolyAB) × List (List PolyAB) := eval% PA_0_0_58
theorem A_0_0_58_eq : C_0_0_8_4.foldl (accumStep 0 0 0 8) A_0_0_57 = A_0_0_58 := by decide +kernel

def PA_0_0_59 : List (List PolyAB) × List (List PolyAB) :=
  PC_0_0_8_5.foldl (accumStep 0 0 0 8) PA_0_0_58
noncomputable def A_0_0_59 : List (List PolyAB) × List (List PolyAB) := eval% PA_0_0_59
theorem A_0_0_59_eq : C_0_0_8_5.foldl (accumStep 0 0 0 8) A_0_0_58 = A_0_0_59 := by decide +kernel

theorem accum_0_0 : accumCornersC 0 0 0 8 = A_0_0_59 := by
  unfold accumCornersC buildCornersC
  rw [show List.range (shapeCap 0 + 2) = [0, 1, 2, 3, 4, 5, 6, 7, 8] from rfl]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, cornersAt_0_0_0, cornersAt_0_0_1, cornersAt_0_0_2, cornersAt_0_0_3, cornersAt_0_0_4, cornersAt_0_0_5, cornersAt_0_0_6, cornersAt_0_0_7, cornersAt_0_0_8,
    List.foldl_append, A_0_0_1_eq, A_0_0_2_eq, A_0_0_3_eq, A_0_0_4_eq, A_0_0_5_eq, A_0_0_6_eq, A_0_0_7_eq, A_0_0_8_eq, A_0_0_9_eq, A_0_0_10_eq, A_0_0_11_eq, A_0_0_12_eq, A_0_0_13_eq, A_0_0_14_eq, A_0_0_15_eq, A_0_0_16_eq, A_0_0_17_eq, A_0_0_18_eq, A_0_0_19_eq, A_0_0_20_eq, A_0_0_21_eq, A_0_0_22_eq, A_0_0_23_eq, A_0_0_24_eq, A_0_0_25_eq, A_0_0_26_eq, A_0_0_27_eq, A_0_0_28_eq, A_0_0_29_eq, A_0_0_30_eq, A_0_0_31_eq, A_0_0_32_eq, A_0_0_33_eq, A_0_0_34_eq, A_0_0_35_eq, A_0_0_36_eq, A_0_0_37_eq, A_0_0_38_eq, A_0_0_39_eq, A_0_0_40_eq, A_0_0_41_eq, A_0_0_42_eq, A_0_0_43_eq, A_0_0_44_eq, A_0_0_45_eq, A_0_0_46_eq, A_0_0_47_eq, A_0_0_48_eq, A_0_0_49_eq, A_0_0_50_eq, A_0_0_51_eq, A_0_0_52_eq, A_0_0_53_eq, A_0_0_54_eq, A_0_0_55_eq, A_0_0_56_eq, A_0_0_57_eq, A_0_0_58_eq, A_0_0_59_eq]

theorem check_0_0 : checkFromAcc 0 0 0 8 A_0_0_59 = true := by decide +kernel

theorem sliceC_0_0 : checkShapeSliceC 0 0 0 8 = true := by
  unfold checkShapeSliceC
  rw [accum_0_0]
  exact check_0_0

theorem slice_0_0 : checkShapeSlice 0 0 0 8 = true := by
  rw [← checkShapeSliceC_eq]
  exact sliceC_0_0

#print axioms slice_0_0

end Uniform2754.ChainDetailed.Product.RankCert
