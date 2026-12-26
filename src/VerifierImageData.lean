import VerifierImageCode
import PairSelectorHalfLoop
import CoverageCode
import Uniform2752Draw
import SplitDecoder

/-! Data for the verifier, from low to high. The two strips follow the
sibling-remainder option in docs/reduction/CandidateWire2752.md. Each
32-byte descriptor contains the radix of the high digit, starting bit
and width of the low digit, then the sibling modulus (zero off-path).
The salt is read directly by SaltReader. -/

namespace Alias29.U2752.Verifier
open ShrincsGolf
open Uniform2752.CountScreen
set_option autoImplicit false
set_option maxRecDepth 6000

def little (n : Nat) : List Byte := Images.unpack 8 8 n
def words (xs : List Nat) : List Byte := xs.flatMap little

theorem words_size (xs : List Nat) : (words xs).length = 8*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (little x ++ words xs).length = _
    rw [List.length_append, ih, little, Images.unpack_len, List.length_cons]
    omega

def control (l : Fin 4) : List Nat :=
  let i := l.val
  let r := layer i
  let cuts := [512,960,512,312]
  let shifts := [9,19,28,37]
  let first := [48,69,91,112]
  [newNX i / 2^64, newNX i, (Draw.reciprocal i).toNat,
    Uniform2753.CountScreen.Rates.hits * newCT i, newCT i,
    r.plain, r.width - 1, r.cuts, cuts[i]!, shifts[i]!,
    0x2000 + (first[i]! - 1)*32, [8,9,8,8][i]!, [56,55,55,56][i]!] ++
  [Coverage.spread.toNat, (Coverage.required i).toNat] ++
  (List.finRange 9).map (fun j => (VerifyCoverage.adjusted i j).toNat) ++
  (List.finRange 9).map (fun j =>
    (PairSelector.Half.rowAddress (base+0x2208) l j).toNat)

-- Each control row contains 33 words. Use a stride of 272 bytes.
def rowData := (List.finRange 4).flatMap fun l => words (control l ++ [0])

def fixed (i : Nat) : List Nat :=
  if i ≤ 133 then
    [if i = 1 then 135 else if i = 133 then 262 else 131,
     92 + 121*(i-1), if i = 133 then 120 else 121, 0]
  else if i ≤ 138 then [([8,3,8,5,5] : List Nat).getD (i-134) 0, 0, 0, 0]
  else if i = 139 then [190214365, 16184, 62, 0]
  else
    let j := i - 140
    [[1263,1237,1233,1242].getD j 0, [16246,16347,16447,16547].getD j 0,
     [101,100,100,101].getD j 0, 0]

/-- Owner first. On short paths one 16 moves from the tree to the
owner climb. The four leaf siblings and final HT3 sibling are separate. -/
def moduli (profile : Nat) : List Nat :=
  let a := profile%2
  let b := profile/2
  [256] ++ ([128,512,512,16,16].take (3+a+b)).reverse ++
  [16,16,32,128,128,512,512,124,1] ++
  ([78,512,512,256,131,32,17,16].take (8-a)).reverse ++
  [8,32,32,120,128,512,512,90,1] ++
  ([256,128,56,32,16,16].take (6-b)).reverse

/-- Low-field matching can put all 131 high digits in the last
quotient group. At m=131 this needs one more high value than a
single ceiling on the full-node radix would give. -/
def pathRadix (m : Nat) : Nat :=
  let q := (2^120 + m - 1) / m
  (131*q + 2^104 - 1) / 2^104

def pathRow (k : Nat) : List Nat :=
  ((moduli k).zipIdx).flatMap fun p =>
    [pathRadix p.1, 16648 + 104*p.2, 104, p.1]

def routines : List Byte :=
  Images.alphabet ++ ((Images.ro.drop 712).take 46) ++ List.replicate 188 0 ++
  little (255^6) ++ PairSelector.Half.data ++ List.replicate 112 0

def fieldData := words ((List.range 143).flatMap fun j => fixed (j+1))
def pathData := words ((List.range 4).flatMap pathRow)

-- Addresses are independent of the size of the instruction list.
def before : List Byte :=
  routines ++ rowData ++ fieldData ++ pathData ++ List.replicate 992 0
def data := before ++ RankFront.data

theorem profiles : ∀ k : Fin 4, (moduli k).length = 36 ∧ (pathRow k).length = 144 := by
  decide +kernel

theorem before_size :
    routines.length = 0x2700 ∧ rowData.length = 1088 ∧ fieldData.length = 4576 ∧
    pathData.length = 4608 ∧ before.length = 0x5300 := by
  have r : routines.length = 0x2700 := by
    simp only [routines, List.length_append, Images.alphabet, Images.ro, Images.unpack_len,
      List.length_take, List.length_drop, List.length_replicate, little, PairSelector.Half.size]
    decide
  have c : rowData.length = 1088 := by
    change ((words (control 0 ++ [0])) ++ (words (control 1 ++ [0])) ++
      (words (control 2 ++ [0])) ++ (words (control 3 ++ [0]))).length = _
    simp only [List.length_append, words_size]
    decide +kernel
  have f : fieldData.length = 4576 := by
    rw [fieldData, words_size]
    decide +kernel
  have p : pathData.length = 4608 := by
    rw [pathData, words_size]
    decide +kernel
  refine ⟨r,c,f,p,?_⟩
  simp only [before, List.length_append, List.length_replicate, r, c, f, p]

theorem data_size : data.length = 106496 ∧ base + data.length = MEMORY_BYTES := by
  rw [data, List.length_append, before_size.2.2.2.2, RankFront.bytes.1]
  decide

#print axioms profiles
#print axioms before_size
#print axioms data_size
end Alias29.U2752.Verifier
