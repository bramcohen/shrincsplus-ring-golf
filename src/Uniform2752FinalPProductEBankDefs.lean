import Uniform2752ProductEdges
import Uniform2752FinalPProductRankCertK_0_0_D
import Uniform2752FinalPProductRankCertK_1_0_D
import Uniform2752FinalPProductRankCertK_1_1_D
import Uniform2752FinalPProductRankCertK_1_2_D
import Uniform2752FinalPProductRankCertK_1_3_D
import Uniform2752FinalPProductRankCertK_1_4_D
import Uniform2752FinalPProductRankCertK_2_0_D
import Uniform2752FinalPProductRankCertK_2_1_D
import Uniform2752FinalPProductRankCertK_2_2_D
import Uniform2752FinalPProductRankCertK_2_3_D
import Uniform2752FinalPProductRankCertK_2_4_D
import Uniform2752FinalPProductRankCertK_4_0_D
import Uniform2752FinalPProductRankCertK_4_1_D
import Uniform2752FinalPProductRankCertK_4_2_D2
import Uniform2752FinalPProductRankCertK_4_3_D2
import Uniform2752FinalPProductRankCertK_4_4_D2
import Uniform2752FinalPProductRankCertK_5_0_D
import Uniform2752FinalPProductRankCertK_5_1_D
import Uniform2752FinalPProductRankCertK_5_2_D
import Uniform2752FinalPProductRankCertK_5_3_D
import Uniform2752FinalPProductRankCertK_5_4_D1
import Mathlib.Tactic.Eval

/-! Reuse the executable rank scans for the proposed edges. The materialized
rows are checked separately by the rank slice proofs. -/
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product.SharedEBank

open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.RankCert
open Uniform2752ProductEdges
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

private def source : Nat → Nat → List StoreK
  | 0, 0 => PSK_0_0
  | 1, 0 => PSK_1_0
  | 1, 1 => PSK_1_1
  | 1, 2 => PSK_1_2
  | 1, 3 => PSK_1_3
  | 1, 4 => PSK_1_4
  | 2, 0 => PSK_2_0
  | 2, 1 => PSK_2_1
  | 2, 2 => PSK_2_2
  | 2, 3 => PSK_2_3
  | 2, 4 => PSK_2_4
  | 4, 0 => PSK_4_0
  | 4, 1 => PSK_4_1
  | 4, 2 => PSK_4_2_2
  | 4, 3 => PSK_4_3_2
  | 4, 4 => PSK_4_4_2
  | 5, 0 => PSK_5_0
  | 5, 1 => PSK_5_1
  | 5, 2 => PSK_5_2
  | 5, 3 => PSK_5_3
  | 5, 4 => PSK_5_4_1
  | _, _ => []

private def finish (m : Nat) : Nat → List PolyAB → List PolyAB
  | _, [] => []
  | k, v :: r =>
      (if k == 0 then [] else filterActiveAB (k+m) 1 v) :: finish m (k+1) r

private def proposal (idx : Nat) : List CompactEdge :=
  let m := idx%5
  let k := idx/5%9
  let role := idx/45%3
  let sh := shapeFromCompactIdx5 (idx/135)
  if idx ≥ 675 ∨ k+m > 8 ∨ (sh = 0 ∧ m ≠ 0) ∨ (role ≠ 0 ∧ (sh < 4 ∨ m = 0)) then []
  else
    let data := ((source sh m).getLast?.getD default).1
    let rows := fromBasis role k m (data.1, data.2.map (finish m 0))
    (rows.getD []).map (makeEdge sh k m)

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_0 : EdgeBank := eval% EdgeBank.build proposal 3 0 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_1 : EdgeBank := eval% EdgeBank.build proposal 3 1 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_2 : EdgeBank := eval% EdgeBank.build proposal 3 2 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_3 : EdgeBank := eval% EdgeBank.build proposal 3 3 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_4 : EdgeBank := eval% EdgeBank.build proposal 3 4 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_5 : EdgeBank := eval% EdgeBank.build proposal 3 5 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_6 : EdgeBank := eval% EdgeBank.build proposal 3 6 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_7 : EdgeBank := eval% EdgeBank.build proposal 3 7 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_8 : EdgeBank := eval% EdgeBank.build proposal 3 8 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_9 : EdgeBank := eval% EdgeBank.build proposal 3 9 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_10 : EdgeBank := eval% EdgeBank.build proposal 3 10 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_11 : EdgeBank := eval% EdgeBank.build proposal 3 11 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_12 : EdgeBank := eval% EdgeBank.build proposal 3 12 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_13 : EdgeBank := eval% EdgeBank.build proposal 3 13 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_14 : EdgeBank := eval% EdgeBank.build proposal 3 14 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_15 : EdgeBank := eval% EdgeBank.build proposal 3 15 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_16 : EdgeBank := eval% EdgeBank.build proposal 3 16 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_17 : EdgeBank := eval% EdgeBank.build proposal 3 17 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_18 : EdgeBank := eval% EdgeBank.build proposal 3 18 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_19 : EdgeBank := eval% EdgeBank.build proposal 3 19 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_20 : EdgeBank := eval% EdgeBank.build proposal 3 20 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_21 : EdgeBank := eval% EdgeBank.build proposal 3 21 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_22 : EdgeBank := eval% EdgeBank.build proposal 3 22 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_23 : EdgeBank := eval% EdgeBank.build proposal 3 23 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_24 : EdgeBank := eval% EdgeBank.build proposal 3 24 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_25 : EdgeBank := eval% EdgeBank.build proposal 3 25 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_26 : EdgeBank := eval% EdgeBank.build proposal 3 26 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_27 : EdgeBank := eval% EdgeBank.build proposal 3 27 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_28 : EdgeBank := eval% EdgeBank.build proposal 3 28 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_29 : EdgeBank := eval% EdgeBank.build proposal 3 29 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_30 : EdgeBank := eval% EdgeBank.build proposal 3 30 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_31 : EdgeBank := eval% EdgeBank.build proposal 3 31 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_32 : EdgeBank := eval% EdgeBank.build proposal 3 32 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_33 : EdgeBank := eval% EdgeBank.build proposal 3 33 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_34 : EdgeBank := eval% EdgeBank.build proposal 3 34 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_35 : EdgeBank := eval% EdgeBank.build proposal 3 35 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_36 : EdgeBank := eval% EdgeBank.build proposal 3 36 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_37 : EdgeBank := eval% EdgeBank.build proposal 3 37 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_38 : EdgeBank := eval% EdgeBank.build proposal 3 38 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_39 : EdgeBank := eval% EdgeBank.build proposal 3 39 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_40 : EdgeBank := eval% EdgeBank.build proposal 3 40 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_41 : EdgeBank := eval% EdgeBank.build proposal 3 41 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_42 : EdgeBank := eval% EdgeBank.build proposal 3 42 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_43 : EdgeBank := eval% EdgeBank.build proposal 3 43 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_44 : EdgeBank := eval% EdgeBank.build proposal 3 44 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_45 : EdgeBank := eval% EdgeBank.build proposal 3 45 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_46 : EdgeBank := eval% EdgeBank.build proposal 3 46 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_47 : EdgeBank := eval% EdgeBank.build proposal 3 47 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_48 : EdgeBank := eval% EdgeBank.build proposal 3 48 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_49 : EdgeBank := eval% EdgeBank.build proposal 3 49 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_50 : EdgeBank := eval% EdgeBank.build proposal 3 50 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_51 : EdgeBank := eval% EdgeBank.build proposal 3 51 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_52 : EdgeBank := eval% EdgeBank.build proposal 3 52 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_53 : EdgeBank := eval% EdgeBank.build proposal 3 53 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_54 : EdgeBank := eval% EdgeBank.build proposal 3 54 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_55 : EdgeBank := eval% EdgeBank.build proposal 3 55 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_56 : EdgeBank := eval% EdgeBank.build proposal 3 56 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_57 : EdgeBank := eval% EdgeBank.build proposal 3 57 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_58 : EdgeBank := eval% EdgeBank.build proposal 3 58 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_59 : EdgeBank := eval% EdgeBank.build proposal 3 59 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_60 : EdgeBank := eval% EdgeBank.build proposal 3 60 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_61 : EdgeBank := eval% EdgeBank.build proposal 3 61 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_62 : EdgeBank := eval% EdgeBank.build proposal 3 62 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_63 : EdgeBank := eval% EdgeBank.build proposal 3 63 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_64 : EdgeBank := eval% EdgeBank.build proposal 3 64 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_65 : EdgeBank := eval% EdgeBank.build proposal 3 65 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_66 : EdgeBank := eval% EdgeBank.build proposal 3 66 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_67 : EdgeBank := eval% EdgeBank.build proposal 3 67 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_68 : EdgeBank := eval% EdgeBank.build proposal 3 68 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_69 : EdgeBank := eval% EdgeBank.build proposal 3 69 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_70 : EdgeBank := eval% EdgeBank.build proposal 3 70 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_71 : EdgeBank := eval% EdgeBank.build proposal 3 71 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_72 : EdgeBank := eval% EdgeBank.build proposal 3 72 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_73 : EdgeBank := eval% EdgeBank.build proposal 3 73 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_74 : EdgeBank := eval% EdgeBank.build proposal 3 74 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_75 : EdgeBank := eval% EdgeBank.build proposal 3 75 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_76 : EdgeBank := eval% EdgeBank.build proposal 3 76 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_77 : EdgeBank := eval% EdgeBank.build proposal 3 77 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_78 : EdgeBank := eval% EdgeBank.build proposal 3 78 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_79 : EdgeBank := eval% EdgeBank.build proposal 3 79 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_80 : EdgeBank := eval% EdgeBank.build proposal 3 80 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_81 : EdgeBank := eval% EdgeBank.build proposal 3 81 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_82 : EdgeBank := eval% EdgeBank.build proposal 3 82 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_83 : EdgeBank := eval% EdgeBank.build proposal 3 83 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_84 : EdgeBank := eval% EdgeBank.build proposal 3 84 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_85 : EdgeBank := eval% EdgeBank.build proposal 3 85 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_86 : EdgeBank := eval% EdgeBank.build proposal 3 86 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_87 : EdgeBank := eval% EdgeBank.build proposal 3 87 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_88 : EdgeBank := eval% EdgeBank.build proposal 3 88 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_89 : EdgeBank := eval% EdgeBank.build proposal 3 89 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_90 : EdgeBank := eval% EdgeBank.build proposal 3 90 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_91 : EdgeBank := eval% EdgeBank.build proposal 3 91 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_92 : EdgeBank := eval% EdgeBank.build proposal 3 92 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_93 : EdgeBank := eval% EdgeBank.build proposal 3 93 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_94 : EdgeBank := eval% EdgeBank.build proposal 3 94 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_95 : EdgeBank := eval% EdgeBank.build proposal 3 95 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_96 : EdgeBank := eval% EdgeBank.build proposal 3 96 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_97 : EdgeBank := eval% EdgeBank.build proposal 3 97 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_98 : EdgeBank := eval% EdgeBank.build proposal 3 98 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_99 : EdgeBank := eval% EdgeBank.build proposal 3 99 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_100 : EdgeBank := eval% EdgeBank.build proposal 3 100 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_101 : EdgeBank := eval% EdgeBank.build proposal 3 101 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_102 : EdgeBank := eval% EdgeBank.build proposal 3 102 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_103 : EdgeBank := eval% EdgeBank.build proposal 3 103 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_104 : EdgeBank := eval% EdgeBank.build proposal 3 104 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_105 : EdgeBank := eval% EdgeBank.build proposal 3 105 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_106 : EdgeBank := eval% EdgeBank.build proposal 3 106 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_107 : EdgeBank := eval% EdgeBank.build proposal 3 107 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_108 : EdgeBank := eval% EdgeBank.build proposal 3 108 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_109 : EdgeBank := eval% EdgeBank.build proposal 3 109 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_110 : EdgeBank := eval% EdgeBank.build proposal 3 110 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_111 : EdgeBank := eval% EdgeBank.build proposal 3 111 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_112 : EdgeBank := eval% EdgeBank.build proposal 3 112 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_113 : EdgeBank := eval% EdgeBank.build proposal 3 113 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_114 : EdgeBank := eval% EdgeBank.build proposal 3 114 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_115 : EdgeBank := eval% EdgeBank.build proposal 3 115 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_116 : EdgeBank := eval% EdgeBank.build proposal 3 116 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_117 : EdgeBank := eval% EdgeBank.build proposal 3 117 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_118 : EdgeBank := eval% EdgeBank.build proposal 3 118 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_119 : EdgeBank := eval% EdgeBank.build proposal 3 119 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_120 : EdgeBank := eval% EdgeBank.build proposal 3 120 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_121 : EdgeBank := eval% EdgeBank.build proposal 3 121 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_122 : EdgeBank := eval% EdgeBank.build proposal 3 122 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_123 : EdgeBank := eval% EdgeBank.build proposal 3 123 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_124 : EdgeBank := eval% EdgeBank.build proposal 3 124 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_125 : EdgeBank := eval% EdgeBank.build proposal 3 125 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_126 : EdgeBank := eval% EdgeBank.build proposal 3 126 128

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
def rawSub_127 : EdgeBank := eval% EdgeBank.build proposal 3 127 128

def proposed : EdgeBank := (.bit (.bit (.bit (.bit (.bit (.bit (.bit rawSub_0 rawSub_64) (.bit rawSub_32 rawSub_96)) (.bit (.bit rawSub_16 rawSub_80) (.bit rawSub_48 rawSub_112))) (.bit (.bit (.bit rawSub_8 rawSub_72) (.bit rawSub_40 rawSub_104)) (.bit (.bit rawSub_24 rawSub_88) (.bit rawSub_56 rawSub_120)))) (.bit (.bit (.bit (.bit rawSub_4 rawSub_68) (.bit rawSub_36 rawSub_100)) (.bit (.bit rawSub_20 rawSub_84) (.bit rawSub_52 rawSub_116))) (.bit (.bit (.bit rawSub_12 rawSub_76) (.bit rawSub_44 rawSub_108)) (.bit (.bit rawSub_28 rawSub_92) (.bit rawSub_60 rawSub_124))))) (.bit (.bit (.bit (.bit (.bit rawSub_2 rawSub_66) (.bit rawSub_34 rawSub_98)) (.bit (.bit rawSub_18 rawSub_82) (.bit rawSub_50 rawSub_114))) (.bit (.bit (.bit rawSub_10 rawSub_74) (.bit rawSub_42 rawSub_106)) (.bit (.bit rawSub_26 rawSub_90) (.bit rawSub_58 rawSub_122)))) (.bit (.bit (.bit (.bit rawSub_6 rawSub_70) (.bit rawSub_38 rawSub_102)) (.bit (.bit rawSub_22 rawSub_86) (.bit rawSub_54 rawSub_118))) (.bit (.bit (.bit rawSub_14 rawSub_78) (.bit rawSub_46 rawSub_110)) (.bit (.bit rawSub_30 rawSub_94) (.bit rawSub_62 rawSub_126)))))) (.bit (.bit (.bit (.bit (.bit (.bit rawSub_1 rawSub_65) (.bit rawSub_33 rawSub_97)) (.bit (.bit rawSub_17 rawSub_81) (.bit rawSub_49 rawSub_113))) (.bit (.bit (.bit rawSub_9 rawSub_73) (.bit rawSub_41 rawSub_105)) (.bit (.bit rawSub_25 rawSub_89) (.bit rawSub_57 rawSub_121)))) (.bit (.bit (.bit (.bit rawSub_5 rawSub_69) (.bit rawSub_37 rawSub_101)) (.bit (.bit rawSub_21 rawSub_85) (.bit rawSub_53 rawSub_117))) (.bit (.bit (.bit rawSub_13 rawSub_77) (.bit rawSub_45 rawSub_109)) (.bit (.bit rawSub_29 rawSub_93) (.bit rawSub_61 rawSub_125))))) (.bit (.bit (.bit (.bit (.bit rawSub_3 rawSub_67) (.bit rawSub_35 rawSub_99)) (.bit (.bit rawSub_19 rawSub_83) (.bit rawSub_51 rawSub_115))) (.bit (.bit (.bit rawSub_11 rawSub_75) (.bit rawSub_43 rawSub_107)) (.bit (.bit rawSub_27 rawSub_91) (.bit rawSub_59 rawSub_123)))) (.bit (.bit (.bit (.bit rawSub_7 rawSub_71) (.bit rawSub_39 rawSub_103)) (.bit (.bit rawSub_23 rawSub_87) (.bit rawSub_55 rawSub_119))) (.bit (.bit (.bit rawSub_15 rawSub_79) (.bit rawSub_47 rawSub_111)) (.bit (.bit rawSub_31 rawSub_95) (.bit rawSub_63 rawSub_127)))))))

def sharedRankGroupLeaf := limit proposed
def buildSharedRankGroupBank : EdgeBank := checked proposed
def sharedEBank : EdgeBank := checked proposed

/- Compatibility with the old subbank equalities. -/
def eSub_0 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 0 128
def eSub_1 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 1 128
def eSub_2 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 2 128
def eSub_3 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 3 128
def eSub_4 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 4 128
def eSub_5 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 5 128
def eSub_6 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 6 128
def eSub_7 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 7 128
def eSub_8 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 8 128
def eSub_9 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 9 128
def eSub_10 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 10 128
def eSub_11 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 11 128
def eSub_12 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 12 128
def eSub_13 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 13 128
def eSub_14 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 14 128
def eSub_15 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 15 128
def eSub_16 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 16 128
def eSub_17 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 17 128
def eSub_18 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 18 128
def eSub_19 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 19 128
def eSub_20 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 20 128
def eSub_21 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 21 128
def eSub_22 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 22 128
def eSub_23 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 23 128
def eSub_24 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 24 128
def eSub_25 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 25 128
def eSub_26 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 26 128
def eSub_27 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 27 128
def eSub_28 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 28 128
def eSub_29 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 29 128
def eSub_30 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 30 128
def eSub_31 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 31 128
def eSub_32 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 32 128
def eSub_33 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 33 128
def eSub_34 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 34 128
def eSub_35 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 35 128
def eSub_36 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 36 128
def eSub_37 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 37 128
def eSub_38 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 38 128
def eSub_39 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 39 128
def eSub_40 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 40 128
def eSub_41 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 41 128
def eSub_42 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 42 128
def eSub_43 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 43 128
def eSub_44 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 44 128
def eSub_45 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 45 128
def eSub_46 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 46 128
def eSub_47 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 47 128
def eSub_48 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 48 128
def eSub_49 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 49 128
def eSub_50 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 50 128
def eSub_51 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 51 128
def eSub_52 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 52 128
def eSub_53 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 53 128
def eSub_54 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 54 128
def eSub_55 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 55 128
def eSub_56 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 56 128
def eSub_57 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 57 128
def eSub_58 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 58 128
def eSub_59 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 59 128
def eSub_60 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 60 128
def eSub_61 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 61 128
def eSub_62 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 62 128
def eSub_63 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 63 128
def eSub_64 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 64 128
def eSub_65 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 65 128
def eSub_66 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 66 128
def eSub_67 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 67 128
def eSub_68 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 68 128
def eSub_69 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 69 128
def eSub_70 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 70 128
def eSub_71 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 71 128
def eSub_72 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 72 128
def eSub_73 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 73 128
def eSub_74 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 74 128
def eSub_75 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 75 128
def eSub_76 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 76 128
def eSub_77 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 77 128
def eSub_78 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 78 128
def eSub_79 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 79 128
def eSub_80 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 80 128
def eSub_81 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 81 128
def eSub_82 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 82 128
def eSub_83 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 83 128
def eSub_84 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 84 128
def eSub_85 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 85 128
def eSub_86 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 86 128
def eSub_87 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 87 128
def eSub_88 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 88 128
def eSub_89 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 89 128
def eSub_90 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 90 128
def eSub_91 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 91 128
def eSub_92 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 92 128
def eSub_93 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 93 128
def eSub_94 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 94 128
def eSub_95 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 95 128
def eSub_96 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 96 128
def eSub_97 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 97 128
def eSub_98 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 98 128
def eSub_99 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 99 128
def eSub_100 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 100 128
def eSub_101 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 101 128
def eSub_102 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 102 128
def eSub_103 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 103 128
def eSub_104 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 104 128
def eSub_105 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 105 128
def eSub_106 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 106 128
def eSub_107 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 107 128
def eSub_108 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 108 128
def eSub_109 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 109 128
def eSub_110 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 110 128
def eSub_111 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 111 128
def eSub_112 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 112 128
def eSub_113 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 113 128
def eSub_114 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 114 128
def eSub_115 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 115 128
def eSub_116 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 116 128
def eSub_117 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 117 128
def eSub_118 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 118 128
def eSub_119 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 119 128
def eSub_120 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 120 128
def eSub_121 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 121 128
def eSub_122 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 122 128
def eSub_123 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 123 128
def eSub_124 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 124 128
def eSub_125 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 125 128
def eSub_126 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 126 128
def eSub_127 : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 127 128

end Uniform2754.ChainDetailed.Product.SharedEBank
