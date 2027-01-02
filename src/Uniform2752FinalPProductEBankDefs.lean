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

section
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def rawSub_0 : EdgeBank := eval% EdgeBank.build proposal 3 0 128
def rawSub_1 : EdgeBank := eval% EdgeBank.build proposal 3 1 128
def rawSub_2 : EdgeBank := eval% EdgeBank.build proposal 3 2 128
def rawSub_3 : EdgeBank := eval% EdgeBank.build proposal 3 3 128
def rawSub_4 : EdgeBank := eval% EdgeBank.build proposal 3 4 128
def rawSub_5 : EdgeBank := eval% EdgeBank.build proposal 3 5 128
def rawSub_6 : EdgeBank := eval% EdgeBank.build proposal 3 6 128
def rawSub_7 : EdgeBank := eval% EdgeBank.build proposal 3 7 128
def rawSub_8 : EdgeBank := eval% EdgeBank.build proposal 3 8 128
def rawSub_9 : EdgeBank := eval% EdgeBank.build proposal 3 9 128
def rawSub_10 : EdgeBank := eval% EdgeBank.build proposal 3 10 128
def rawSub_11 : EdgeBank := eval% EdgeBank.build proposal 3 11 128
def rawSub_12 : EdgeBank := eval% EdgeBank.build proposal 3 12 128
def rawSub_13 : EdgeBank := eval% EdgeBank.build proposal 3 13 128
def rawSub_14 : EdgeBank := eval% EdgeBank.build proposal 3 14 128
def rawSub_15 : EdgeBank := eval% EdgeBank.build proposal 3 15 128
def rawSub_16 : EdgeBank := eval% EdgeBank.build proposal 3 16 128
def rawSub_17 : EdgeBank := eval% EdgeBank.build proposal 3 17 128
def rawSub_18 : EdgeBank := eval% EdgeBank.build proposal 3 18 128
def rawSub_19 : EdgeBank := eval% EdgeBank.build proposal 3 19 128
def rawSub_20 : EdgeBank := eval% EdgeBank.build proposal 3 20 128
def rawSub_21 : EdgeBank := eval% EdgeBank.build proposal 3 21 128
def rawSub_22 : EdgeBank := eval% EdgeBank.build proposal 3 22 128
def rawSub_23 : EdgeBank := eval% EdgeBank.build proposal 3 23 128
def rawSub_24 : EdgeBank := eval% EdgeBank.build proposal 3 24 128
def rawSub_25 : EdgeBank := eval% EdgeBank.build proposal 3 25 128
def rawSub_26 : EdgeBank := eval% EdgeBank.build proposal 3 26 128
def rawSub_27 : EdgeBank := eval% EdgeBank.build proposal 3 27 128
def rawSub_28 : EdgeBank := eval% EdgeBank.build proposal 3 28 128
def rawSub_29 : EdgeBank := eval% EdgeBank.build proposal 3 29 128
def rawSub_30 : EdgeBank := eval% EdgeBank.build proposal 3 30 128
def rawSub_31 : EdgeBank := eval% EdgeBank.build proposal 3 31 128
def rawSub_32 : EdgeBank := eval% EdgeBank.build proposal 3 32 128
def rawSub_33 : EdgeBank := eval% EdgeBank.build proposal 3 33 128
def rawSub_34 : EdgeBank := eval% EdgeBank.build proposal 3 34 128
def rawSub_35 : EdgeBank := eval% EdgeBank.build proposal 3 35 128
def rawSub_36 : EdgeBank := eval% EdgeBank.build proposal 3 36 128
def rawSub_37 : EdgeBank := eval% EdgeBank.build proposal 3 37 128
def rawSub_38 : EdgeBank := eval% EdgeBank.build proposal 3 38 128
def rawSub_39 : EdgeBank := eval% EdgeBank.build proposal 3 39 128
def rawSub_40 : EdgeBank := eval% EdgeBank.build proposal 3 40 128
def rawSub_41 : EdgeBank := eval% EdgeBank.build proposal 3 41 128
def rawSub_42 : EdgeBank := eval% EdgeBank.build proposal 3 42 128
def rawSub_43 : EdgeBank := eval% EdgeBank.build proposal 3 43 128
def rawSub_44 : EdgeBank := eval% EdgeBank.build proposal 3 44 128
def rawSub_45 : EdgeBank := eval% EdgeBank.build proposal 3 45 128
def rawSub_46 : EdgeBank := eval% EdgeBank.build proposal 3 46 128
def rawSub_47 : EdgeBank := eval% EdgeBank.build proposal 3 47 128
def rawSub_48 : EdgeBank := eval% EdgeBank.build proposal 3 48 128
def rawSub_49 : EdgeBank := eval% EdgeBank.build proposal 3 49 128
def rawSub_50 : EdgeBank := eval% EdgeBank.build proposal 3 50 128
def rawSub_51 : EdgeBank := eval% EdgeBank.build proposal 3 51 128
def rawSub_52 : EdgeBank := eval% EdgeBank.build proposal 3 52 128
def rawSub_53 : EdgeBank := eval% EdgeBank.build proposal 3 53 128
def rawSub_54 : EdgeBank := eval% EdgeBank.build proposal 3 54 128
def rawSub_55 : EdgeBank := eval% EdgeBank.build proposal 3 55 128
def rawSub_56 : EdgeBank := eval% EdgeBank.build proposal 3 56 128
def rawSub_57 : EdgeBank := eval% EdgeBank.build proposal 3 57 128
def rawSub_58 : EdgeBank := eval% EdgeBank.build proposal 3 58 128
def rawSub_59 : EdgeBank := eval% EdgeBank.build proposal 3 59 128
def rawSub_60 : EdgeBank := eval% EdgeBank.build proposal 3 60 128
def rawSub_61 : EdgeBank := eval% EdgeBank.build proposal 3 61 128
def rawSub_62 : EdgeBank := eval% EdgeBank.build proposal 3 62 128
def rawSub_63 : EdgeBank := eval% EdgeBank.build proposal 3 63 128
def rawSub_64 : EdgeBank := eval% EdgeBank.build proposal 3 64 128
def rawSub_65 : EdgeBank := eval% EdgeBank.build proposal 3 65 128
def rawSub_66 : EdgeBank := eval% EdgeBank.build proposal 3 66 128
def rawSub_67 : EdgeBank := eval% EdgeBank.build proposal 3 67 128
def rawSub_68 : EdgeBank := eval% EdgeBank.build proposal 3 68 128
def rawSub_69 : EdgeBank := eval% EdgeBank.build proposal 3 69 128
def rawSub_70 : EdgeBank := eval% EdgeBank.build proposal 3 70 128
def rawSub_71 : EdgeBank := eval% EdgeBank.build proposal 3 71 128
def rawSub_72 : EdgeBank := eval% EdgeBank.build proposal 3 72 128
def rawSub_73 : EdgeBank := eval% EdgeBank.build proposal 3 73 128
def rawSub_74 : EdgeBank := eval% EdgeBank.build proposal 3 74 128
def rawSub_75 : EdgeBank := eval% EdgeBank.build proposal 3 75 128
def rawSub_76 : EdgeBank := eval% EdgeBank.build proposal 3 76 128
def rawSub_77 : EdgeBank := eval% EdgeBank.build proposal 3 77 128
def rawSub_78 : EdgeBank := eval% EdgeBank.build proposal 3 78 128
def rawSub_79 : EdgeBank := eval% EdgeBank.build proposal 3 79 128
def rawSub_80 : EdgeBank := eval% EdgeBank.build proposal 3 80 128
def rawSub_81 : EdgeBank := eval% EdgeBank.build proposal 3 81 128
def rawSub_82 : EdgeBank := eval% EdgeBank.build proposal 3 82 128
def rawSub_83 : EdgeBank := eval% EdgeBank.build proposal 3 83 128
def rawSub_84 : EdgeBank := eval% EdgeBank.build proposal 3 84 128
def rawSub_85 : EdgeBank := eval% EdgeBank.build proposal 3 85 128
def rawSub_86 : EdgeBank := eval% EdgeBank.build proposal 3 86 128
def rawSub_87 : EdgeBank := eval% EdgeBank.build proposal 3 87 128
def rawSub_88 : EdgeBank := eval% EdgeBank.build proposal 3 88 128
def rawSub_89 : EdgeBank := eval% EdgeBank.build proposal 3 89 128
def rawSub_90 : EdgeBank := eval% EdgeBank.build proposal 3 90 128
def rawSub_91 : EdgeBank := eval% EdgeBank.build proposal 3 91 128
def rawSub_92 : EdgeBank := eval% EdgeBank.build proposal 3 92 128
def rawSub_93 : EdgeBank := eval% EdgeBank.build proposal 3 93 128
def rawSub_94 : EdgeBank := eval% EdgeBank.build proposal 3 94 128
def rawSub_95 : EdgeBank := eval% EdgeBank.build proposal 3 95 128
def rawSub_96 : EdgeBank := eval% EdgeBank.build proposal 3 96 128
def rawSub_97 : EdgeBank := eval% EdgeBank.build proposal 3 97 128
def rawSub_98 : EdgeBank := eval% EdgeBank.build proposal 3 98 128
def rawSub_99 : EdgeBank := eval% EdgeBank.build proposal 3 99 128
def rawSub_100 : EdgeBank := eval% EdgeBank.build proposal 3 100 128
def rawSub_101 : EdgeBank := eval% EdgeBank.build proposal 3 101 128
def rawSub_102 : EdgeBank := eval% EdgeBank.build proposal 3 102 128
def rawSub_103 : EdgeBank := eval% EdgeBank.build proposal 3 103 128
def rawSub_104 : EdgeBank := eval% EdgeBank.build proposal 3 104 128
def rawSub_105 : EdgeBank := eval% EdgeBank.build proposal 3 105 128
def rawSub_106 : EdgeBank := eval% EdgeBank.build proposal 3 106 128
def rawSub_107 : EdgeBank := eval% EdgeBank.build proposal 3 107 128
def rawSub_108 : EdgeBank := eval% EdgeBank.build proposal 3 108 128
def rawSub_109 : EdgeBank := eval% EdgeBank.build proposal 3 109 128
def rawSub_110 : EdgeBank := eval% EdgeBank.build proposal 3 110 128
def rawSub_111 : EdgeBank := eval% EdgeBank.build proposal 3 111 128
def rawSub_112 : EdgeBank := eval% EdgeBank.build proposal 3 112 128
def rawSub_113 : EdgeBank := eval% EdgeBank.build proposal 3 113 128
def rawSub_114 : EdgeBank := eval% EdgeBank.build proposal 3 114 128
def rawSub_115 : EdgeBank := eval% EdgeBank.build proposal 3 115 128
def rawSub_116 : EdgeBank := eval% EdgeBank.build proposal 3 116 128
def rawSub_117 : EdgeBank := eval% EdgeBank.build proposal 3 117 128
def rawSub_118 : EdgeBank := eval% EdgeBank.build proposal 3 118 128
def rawSub_119 : EdgeBank := eval% EdgeBank.build proposal 3 119 128
def rawSub_120 : EdgeBank := eval% EdgeBank.build proposal 3 120 128
def rawSub_121 : EdgeBank := eval% EdgeBank.build proposal 3 121 128
def rawSub_122 : EdgeBank := eval% EdgeBank.build proposal 3 122 128
def rawSub_123 : EdgeBank := eval% EdgeBank.build proposal 3 123 128
def rawSub_124 : EdgeBank := eval% EdgeBank.build proposal 3 124 128
def rawSub_125 : EdgeBank := eval% EdgeBank.build proposal 3 125 128
def rawSub_126 : EdgeBank := eval% EdgeBank.build proposal 3 126 128
def rawSub_127 : EdgeBank := eval% EdgeBank.build proposal 3 127 128
end

def proposed : EdgeBank := (.bit (.bit (.bit (.bit (.bit (.bit (.bit rawSub_0 rawSub_64) (.bit rawSub_32 rawSub_96)) (.bit (.bit rawSub_16 rawSub_80) (.bit rawSub_48 rawSub_112))) (.bit (.bit (.bit rawSub_8 rawSub_72) (.bit rawSub_40 rawSub_104)) (.bit (.bit rawSub_24 rawSub_88) (.bit rawSub_56 rawSub_120)))) (.bit (.bit (.bit (.bit rawSub_4 rawSub_68) (.bit rawSub_36 rawSub_100)) (.bit (.bit rawSub_20 rawSub_84) (.bit rawSub_52 rawSub_116))) (.bit (.bit (.bit rawSub_12 rawSub_76) (.bit rawSub_44 rawSub_108)) (.bit (.bit rawSub_28 rawSub_92) (.bit rawSub_60 rawSub_124))))) (.bit (.bit (.bit (.bit (.bit rawSub_2 rawSub_66) (.bit rawSub_34 rawSub_98)) (.bit (.bit rawSub_18 rawSub_82) (.bit rawSub_50 rawSub_114))) (.bit (.bit (.bit rawSub_10 rawSub_74) (.bit rawSub_42 rawSub_106)) (.bit (.bit rawSub_26 rawSub_90) (.bit rawSub_58 rawSub_122)))) (.bit (.bit (.bit (.bit rawSub_6 rawSub_70) (.bit rawSub_38 rawSub_102)) (.bit (.bit rawSub_22 rawSub_86) (.bit rawSub_54 rawSub_118))) (.bit (.bit (.bit rawSub_14 rawSub_78) (.bit rawSub_46 rawSub_110)) (.bit (.bit rawSub_30 rawSub_94) (.bit rawSub_62 rawSub_126)))))) (.bit (.bit (.bit (.bit (.bit (.bit rawSub_1 rawSub_65) (.bit rawSub_33 rawSub_97)) (.bit (.bit rawSub_17 rawSub_81) (.bit rawSub_49 rawSub_113))) (.bit (.bit (.bit rawSub_9 rawSub_73) (.bit rawSub_41 rawSub_105)) (.bit (.bit rawSub_25 rawSub_89) (.bit rawSub_57 rawSub_121)))) (.bit (.bit (.bit (.bit rawSub_5 rawSub_69) (.bit rawSub_37 rawSub_101)) (.bit (.bit rawSub_21 rawSub_85) (.bit rawSub_53 rawSub_117))) (.bit (.bit (.bit rawSub_13 rawSub_77) (.bit rawSub_45 rawSub_109)) (.bit (.bit rawSub_29 rawSub_93) (.bit rawSub_61 rawSub_125))))) (.bit (.bit (.bit (.bit (.bit rawSub_3 rawSub_67) (.bit rawSub_35 rawSub_99)) (.bit (.bit rawSub_19 rawSub_83) (.bit rawSub_51 rawSub_115))) (.bit (.bit (.bit rawSub_11 rawSub_75) (.bit rawSub_43 rawSub_107)) (.bit (.bit rawSub_27 rawSub_91) (.bit rawSub_59 rawSub_123)))) (.bit (.bit (.bit (.bit rawSub_7 rawSub_71) (.bit rawSub_39 rawSub_103)) (.bit (.bit rawSub_23 rawSub_87) (.bit rawSub_55 rawSub_119))) (.bit (.bit (.bit rawSub_15 rawSub_79) (.bit rawSub_47 rawSub_111)) (.bit (.bit rawSub_31 rawSub_95) (.bit rawSub_63 rawSub_127)))))))

def sharedRankGroupLeaf := limit proposed
def buildSharedRankGroupBank : EdgeBank := checked proposed
def sharedEBank : EdgeBank := checked proposed

private abbrev B (k : ℕ) : EdgeBank := EdgeBank.build sharedRankGroupLeaf 3 k 128
def eSub_0 := B 0
def eSub_1 := B 1
def eSub_2 := B 2
def eSub_3 := B 3
def eSub_4 := B 4
def eSub_5 := B 5
def eSub_6 := B 6
def eSub_7 := B 7
def eSub_8 := B 8
def eSub_9 := B 9
def eSub_10 := B 10
def eSub_11 := B 11
def eSub_12 := B 12
def eSub_13 := B 13
def eSub_14 := B 14
def eSub_15 := B 15
def eSub_16 := B 16
def eSub_17 := B 17
def eSub_18 := B 18
def eSub_19 := B 19
def eSub_20 := B 20
def eSub_21 := B 21
def eSub_22 := B 22
def eSub_23 := B 23
def eSub_24 := B 24
def eSub_25 := B 25
def eSub_26 := B 26
def eSub_27 := B 27
def eSub_28 := B 28
def eSub_29 := B 29
def eSub_30 := B 30
def eSub_31 := B 31
def eSub_32 := B 32
def eSub_33 := B 33
def eSub_34 := B 34
def eSub_35 := B 35
def eSub_36 := B 36
def eSub_37 := B 37
def eSub_38 := B 38
def eSub_39 := B 39
def eSub_40 := B 40
def eSub_41 := B 41
def eSub_42 := B 42
def eSub_43 := B 43
def eSub_44 := B 44
def eSub_45 := B 45
def eSub_46 := B 46
def eSub_47 := B 47
def eSub_48 := B 48
def eSub_49 := B 49
def eSub_50 := B 50
def eSub_51 := B 51
def eSub_52 := B 52
def eSub_53 := B 53
def eSub_54 := B 54
def eSub_55 := B 55
def eSub_56 := B 56
def eSub_57 := B 57
def eSub_58 := B 58
def eSub_59 := B 59
def eSub_60 := B 60
def eSub_61 := B 61
def eSub_62 := B 62
def eSub_63 := B 63
def eSub_64 := B 64
def eSub_65 := B 65
def eSub_66 := B 66
def eSub_67 := B 67
def eSub_68 := B 68
def eSub_69 := B 69
def eSub_70 := B 70
def eSub_71 := B 71
def eSub_72 := B 72
def eSub_73 := B 73
def eSub_74 := B 74
def eSub_75 := B 75
def eSub_76 := B 76
def eSub_77 := B 77
def eSub_78 := B 78
def eSub_79 := B 79
def eSub_80 := B 80
def eSub_81 := B 81
def eSub_82 := B 82
def eSub_83 := B 83
def eSub_84 := B 84
def eSub_85 := B 85
def eSub_86 := B 86
def eSub_87 := B 87
def eSub_88 := B 88
def eSub_89 := B 89
def eSub_90 := B 90
def eSub_91 := B 91
def eSub_92 := B 92
def eSub_93 := B 93
def eSub_94 := B 94
def eSub_95 := B 95
def eSub_96 := B 96
def eSub_97 := B 97
def eSub_98 := B 98
def eSub_99 := B 99
def eSub_100 := B 100
def eSub_101 := B 101
def eSub_102 := B 102
def eSub_103 := B 103
def eSub_104 := B 104
def eSub_105 := B 105
def eSub_106 := B 106
def eSub_107 := B 107
def eSub_108 := B 108
def eSub_109 := B 109
def eSub_110 := B 110
def eSub_111 := B 111
def eSub_112 := B 112
def eSub_113 := B 113
def eSub_114 := B 114
def eSub_115 := B 115
def eSub_116 := B 116
def eSub_117 := B 117
def eSub_118 := B 118
def eSub_119 := B 119
def eSub_120 := B 120
def eSub_121 := B 121
def eSub_122 := B 122
def eSub_123 := B 123
def eSub_124 := B 124
def eSub_125 := B 125
def eSub_126 := B 126
def eSub_127 := B 127

end Uniform2754.ChainDetailed.Product.SharedEBank
