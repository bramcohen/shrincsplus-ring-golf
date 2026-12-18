import Alias29CachedRows
import Alias29BlockSum
namespace Short2755.Primary.RootGame.Alias29.Paths
open _root_.Alias29 _root_.Alias29.CDF
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 18000
def canonBlock (b : ℕ) := if b < 2 then b else if b < 8 then 2 else 8
theorem canonData (b : ℕ) : radix (canonBlock b) = radix b ∧
    cap (canonBlock b) = cap b ∧ lookup (canonBlock b) = lookup b := by
  by_cases h : b < 2
  · simp [canonBlock,h]
  have u : b ≠ 0 := by omega
  have v : b ≠ 1 := by omega
  by_cases d : b < 8 <;> norm_num [canonBlock,radix,cap,lookup,h,u,v,d]
theorem canonList (b v : ℕ) (t : Quad) (l : List Atom) :
    evalList (canonBlock b) v t l = evalList b v t l := by
  obtain ⟨a,d,e⟩ := canonData b
  unfold evalList
  apply congrArg List.sum
  apply List.map_congr_left
  intro q _
  have h : visits (canonBlock b) q t ↔ visits b q t := by simp only [visits,d]
  have w : restrictTo (canonBlock b) q t = restrictTo b q t := by
    funext i; simp only [restrictTo,d]
  simp only [rowAtom,h,packed,a,e,w]
def readGrid (b s m k a c : ℕ) :=
  FastRows.known.read ⟨false,canonBlock b,s,if a+c=0 then 2 else m,k,a,c⟩
def readMark (b s d k a c : ℕ) :=
  FastRows.known.read ⟨true,canonBlock b,s,d,k,a,c⟩

theorem gridCorrect (b s m k a c : ℕ) (hs : s ≤ 4) (hm : m=0 ∨ m=2) :
    readGrid b s m k a c = FastRows.code b s m k a c := by
  have u : (if a+c=0 then 2 else m)=0 ∨ (if a+c=0 then 2 else m)=2 := by split <;> omega
  rw [readGrid,FastRows.readRows]
  simp only [FastRows.Query.compute,Bool.false_eq_true,if_false]
  rw [code_ok _ _ _ _ _ _ hs u,code_ok _ _ _ _ _ _ hs hm]
  obtain ⟨a1,d,e⟩ := canonData b
  have p : productAt (canonBlock b) (base^12) s (if a+c=0 then 2 else m) k a c =
      productAt b (base^12) s m k a c := by
    funext t
    by_cases h : a+c=0
    · simp only [productAt,show a=0 by omega,show c=0 by omega,pow_zero,canonList]
    · simp only [productAt,h,if_false,canonList]
  simp only [code,p,gridValue,packed,a1,d,e,multi]
theorem markCorrect (b s d k a c : ℕ) (hs : s ≤ 4) (hd : d ∈ Set.Icc 1 4) :
    readMark b s d k a c = FastRows.markValue b s d k a c FastRows.base := by
  rw [readMark,FastRows.readRows]
  simp only [FastRows.Query.compute,if_true]
  let e := Equiv.refl (Groups k a c)
  rw [markLink _ _ _ _ _ _ e hs hd,markLink b _ _ _ _ _ e hs hd,← markedPack,← markedPack]
  obtain ⟨a1,d1,e1⟩ := canonData b
  simp only [gridValue,packed,a1,d1,e1,markedList,canonList]
#print axioms gridCorrect
#print axioms markCorrect
end
end Short2755.Primary.RootGame.Alias29.Paths
