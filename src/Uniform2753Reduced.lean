import Uniform2753Caps
import Uniform2753Residues
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Num
namespace Uniform2753.Residues
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000
def Failed (l m n T : ℕ) (hm : 0 < m) :=
  pr (fun v : (Fin n → Fin (2^64) × Fin (2^l)) × (Fin n → Fin (2^64) × Fin (2^l)) =>
    cnt (matchLabel (2^64) l m hm ∘ v.1) (matchLabel (2^64) l m hm ∘ v.2) < T)
theorem reduced_pair0_0_41 (l : ℕ) (hl : l = 119 ∨ l = 120) :
    Failed l 124 10611 898520 (by decide) ≤ 4093 / 2^(41+12) :=
  transfer (l:=l) (by decide) (by decide) (by rcases hl with rfl|rfl <;> decide +kernel) pair0_0_41
theorem reduced_pair0_1_41 (l : ℕ) (hl : l = 119 ∨ l = 120) :
    Failed l 512 2430 10611 (by decide) ≤ 4093 / 2^(41+12) :=
  transfer (l:=l) (by decide) (by decide) (by rcases hl with rfl|rfl <;> decide +kernel) pair0_1_41
theorem reduced_pair0_2_41 (l : ℕ) (hl : l = 119 ∨ l = 120) :
    Failed l 256 861 2430 (by decide) ≤ 4093 / 2^(41+12) :=
  transfer (l:=l) (by decide) (by decide) (by rcases hl with rfl|rfl <;> decide +kernel) pair0_2_41
theorem reduced_pair0_3_41 (l : ℕ) (hl : l = 119 ∨ l = 120) :
    Failed l 128 385 861 (by decide) ≤ 4093 / 2^(41+12) :=
  transfer (l:=l) (by decide) (by decide) (by rcases hl with rfl|rfl <;> decide +kernel) pair0_3_41
theorem reduced_pair0_4_41 (l : ℕ) (hl : l = 119 ∨ l = 120) :
    Failed l 64 198 385 (by decide) ≤ 4093 / 2^(41+12) :=
  transfer (l:=l) (by decide) (by decide) (by rcases hl with rfl|rfl <;> decide +kernel) pair0_4_41
theorem reduced_pair0_5_41 (l : ℕ) (hl : l = 119 ∨ l = 120) :
    Failed l 32 112 198 (by decide) ≤ 4093 / 2^(41+12) :=
  transfer (l:=l) (by decide) (by decide) (by rcases hl with rfl|rfl <;> decide +kernel) pair0_5_41
theorem reduced_pair0_6_41 (l : ℕ) (hl : l = 119 ∨ l = 120) :
    Failed l 16 72 112 (by decide) ≤ 4093 / 2^(41+12) :=
  transfer (l:=l) (by decide) (by decide) (by rcases hl with rfl|rfl <;> decide +kernel) pair0_6_41
theorem reduced_pair0_7_41 (l : ℕ) (hl : l = 119 ∨ l = 120) :
    Failed l 16 64 72 (by decide) ≤ 4093 / 2^(41+12) :=
  transfer (l:=l) (by decide) (by decide) (by rcases hl with rfl|rfl <;> decide +kernel) pair0_7_41
theorem reduced_pair1_0_46 (l : ℕ) (hl : l = 119 ∨ l = 120) :
    Failed l 78 9270 1090041 (by decide) ≤ 4093 / 2^(46+12) :=
  transfer (l:=l) (by decide) (by decide) (by rcases hl with rfl|rfl <;> decide +kernel) pair1_0_46
theorem reduced_pair1_1_46 (l : ℕ) (hl : l = 119 ∨ l = 120) :
    Failed l 512 2283 9270 (by decide) ≤ 4093 / 2^(46+12) :=
  transfer (l:=l) (by decide) (by decide) (by rcases hl with rfl|rfl <;> decide +kernel) pair1_1_46
theorem reduced_pair1_2_46 (l : ℕ) (hl : l = 119 ∨ l = 120) :
    Failed l 256 841 2283 (by decide) ≤ 4093 / 2^(46+12) :=
  transfer (l:=l) (by decide) (by decide) (by rcases hl with rfl|rfl <;> decide +kernel) pair1_2_46
theorem reduced_pair1_3_46 (l : ℕ) (hl : l = 119 ∨ l = 120) :
    Failed l 128 385 841 (by decide) ≤ 4093 / 2^(46+12) :=
  transfer (l:=l) (by decide) (by decide) (by rcases hl with rfl|rfl <;> decide +kernel) pair1_3_46
theorem reduced_pair1_4_46 (l : ℕ) (hl : l = 119 ∨ l = 120) :
    Failed l 54 185 385 (by decide) ≤ 4093 / 2^(46+12) :=
  transfer (l:=l) (by decide) (by decide) (by rcases hl with rfl|rfl <;> decide +kernel) pair1_4_46
theorem reduced_pair1_5_46 (l : ℕ) (hl : l = 119 ∨ l = 120) :
    Failed l 32 112 185 (by decide) ≤ 4093 / 2^(46+12) :=
  transfer (l:=l) (by decide) (by decide) (by rcases hl with rfl|rfl <;> decide +kernel) pair1_5_46
theorem reduced_pair1_6_46 (l : ℕ) (hl : l = 119 ∨ l = 120) :
    Failed l 16 75 112 (by decide) ≤ 4093 / 2^(46+12) :=
  transfer (l:=l) (by decide) (by decide) (by rcases hl with rfl|rfl <;> decide +kernel) pair1_6_46
theorem reduced_pair1_7_46 (l : ℕ) (hl : l = 119 ∨ l = 120) :
    Failed l 16 68 75 (by decide) ≤ 4093 / 2^(46+12) :=
  transfer (l:=l) (by decide) (by decide) (by rcases hl with rfl|rfl <;> decide +kernel) pair1_7_46
theorem reduced_pair2_0_52 (l : ℕ) (hl : l = 119 ∨ l = 120) :
    Failed l 90 10988 1328199 (by decide) ≤ 4093 / 2^(52+12) :=
  transfer (l:=l) (by decide) (by decide) (by rcases hl with rfl|rfl <;> decide +kernel) pair2_0_52
theorem reduced_pair2_1_52 (l : ℕ) (hl : l = 119 ∨ l = 120) :
    Failed l 512 2482 10988 (by decide) ≤ 4093 / 2^(52+12) :=
  transfer (l:=l) (by decide) (by decide) (by rcases hl with rfl|rfl <;> decide +kernel) pair2_1_52
theorem reduced_pair2_2_52 (l : ℕ) (hl : l = 119 ∨ l = 120) :
    Failed l 256 878 2482 (by decide) ≤ 4093 / 2^(52+12) :=
  transfer (l:=l) (by decide) (by decide) (by rcases hl with rfl|rfl <;> decide +kernel) pair2_2_52
theorem reduced_pair2_3_52 (l : ℕ) (hl : l = 119 ∨ l = 120) :
    Failed l 128 395 878 (by decide) ≤ 4093 / 2^(52+12) :=
  transfer (l:=l) (by decide) (by decide) (by rcases hl with rfl|rfl <;> decide +kernel) pair2_3_52
theorem reduced_pair2_4_52 (l : ℕ) (hl : l = 119 ∨ l = 120) :
    Failed l 60 199 395 (by decide) ≤ 4093 / 2^(52+12) :=
  transfer (l:=l) (by decide) (by decide) (by rcases hl with rfl|rfl <;> decide +kernel) pair2_4_52
theorem reduced_pair2_5_52 (l : ℕ) (hl : l = 119 ∨ l = 120) :
    Failed l 32 118 199 (by decide) ≤ 4093 / 2^(52+12) :=
  transfer (l:=l) (by decide) (by decide) (by rcases hl with rfl|rfl <;> decide +kernel) pair2_5_52
theorem reduced_pair2_6_52 (l : ℕ) (hl : l = 119 ∨ l = 120) :
    Failed l 16 79 118 (by decide) ≤ 4093 / 2^(52+12) :=
  transfer (l:=l) (by decide) (by decide) (by rcases hl with rfl|rfl <;> decide +kernel) pair2_6_52
theorem reduced_pair2_7_52 (l : ℕ) (hl : l = 119 ∨ l = 120) :
    Failed l 8 61 79 (by decide) ≤ 4093 / 2^(52+12) :=
  transfer (l:=l) (by decide) (by decide) (by rcases hl with rfl|rfl <;> decide +kernel) pair2_7_52
theorem reduced_pair3_1_140 (l : ℕ) (hl : l = 119 ∨ l = 120) :
    Failed l 256 1492 7183 (by decide) ≤ 4093 / 2^(140+12) :=
  transfer (l:=l) (by decide) (by decide) (by rcases hl with rfl|rfl <;> decide +kernel) pair3_1_140
theorem reduced_pair3_1_100 (l : ℕ) (hl : l = 119 ∨ l = 120) :
    Failed l 256 1490 7183 (by decide) ≤ 4093 / 2^(100+12) :=
  transfer (l:=l) (by decide) (by decide) (by rcases hl with rfl|rfl <;> decide +kernel) pair3_1_100
theorem reduced_pair3_2_140 (l : ℕ) (hl : l = 119 ∨ l = 120) :
    Failed l 128 543 1492 (by decide) ≤ 4093 / 2^(140+12) :=
  transfer (l:=l) (by decide) (by decide) (by rcases hl with rfl|rfl <;> decide +kernel) pair3_2_140
theorem reduced_pair3_2_100 (l : ℕ) (hl : l = 119 ∨ l = 120) :
    Failed l 128 541 1492 (by decide) ≤ 4093 / 2^(100+12) :=
  transfer (l:=l) (by decide) (by decide) (by rcases hl with rfl|rfl <;> decide +kernel) pair3_2_100
theorem reduced_pair3_3_140 (l : ℕ) (hl : l = 119 ∨ l = 120) :
    Failed l 56 263 543 (by decide) ≤ 4093 / 2^(140+12) :=
  transfer (l:=l) (by decide) (by decide) (by rcases hl with rfl|rfl <;> decide +kernel) pair3_3_140
theorem reduced_pair3_3_100 (l : ℕ) (hl : l = 119 ∨ l = 120) :
    Failed l 56 261 543 (by decide) ≤ 4093 / 2^(100+12) :=
  transfer (l:=l) (by decide) (by decide) (by rcases hl with rfl|rfl <;> decide +kernel) pair3_3_100
theorem reduced_pair3_4_140 (l : ℕ) (hl : l = 119 ∨ l = 120) :
    Failed l 32 180 263 (by decide) ≤ 4093 / 2^(140+12) :=
  transfer (l:=l) (by decide) (by decide) (by rcases hl with rfl|rfl <;> decide +kernel) pair3_4_140
theorem reduced_pair3_4_100 (l : ℕ) (hl : l = 119 ∨ l = 120) :
    Failed l 32 178 263 (by decide) ≤ 4093 / 2^(100+12) :=
  transfer (l:=l) (by decide) (by decide) (by rcases hl with rfl|rfl <;> decide +kernel) pair3_4_100
theorem reduced_pair3_5_140 (l : ℕ) (hl : l = 119 ∨ l = 120) :
    Failed l 16 144 180 (by decide) ≤ 4093 / 2^(140+12) :=
  transfer (l:=l) (by decide) (by decide) (by rcases hl with rfl|rfl <;> decide +kernel) pair3_5_140
theorem reduced_pair3_5_100 (l : ℕ) (hl : l = 119 ∨ l = 120) :
    Failed l 16 142 180 (by decide) ≤ 4093 / 2^(100+12) :=
  transfer (l:=l) (by decide) (by decide) (by rcases hl with rfl|rfl <;> decide +kernel) pair3_5_100
theorem reduced_pair3_6_140 (l : ℕ) (hl : l = 119 ∨ l = 120) :
    Failed l 16 140 144 (by decide) ≤ 4093 / 2^(140+12) :=
  transfer (l:=l) (by decide) (by decide) (by rcases hl with rfl|rfl <;> decide +kernel) pair3_6_140
theorem reduced_pair3_6_100 (l : ℕ) (hl : l = 119 ∨ l = 120) :
    Failed l 16 138 144 (by decide) ≤ 4093 / 2^(100+12) :=
  transfer (l:=l) (by decide) (by decide) (by rcases hl with rfl|rfl <;> decide +kernel) pair3_6_100
#print axioms reduced_pair0_0_41
end
end Uniform2753.Residues
