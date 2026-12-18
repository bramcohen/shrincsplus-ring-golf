import Uniform2754ChainBinsSparse
import Uniform2754ChainBinsPlainRole
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill.Batch
open Finset Uniform2754.Small.Packed.Dense Uniform2754.Small.Digits
set_option maxHeartbeats 2800000
set_option maxRecDepth 16000

def width (n : ℕ) := 5 * min 4 n + 1
def slot (n i : ℕ) := if i = 5 * min 4 n then (n,0,0,0) else
  (n-(i/5+1), i/5, 1, bundleRole .free (8*(i%5)))
def eval (u b n i : ℕ) :=
  let (k,t,l,r) := slot n i
  sparseFused u b k t l r
def vec (n : ℕ) (f : ℕ → ℤ) := (List.range (width n)).map f

def row (u b n x y z₀ height i : ℕ) :=
  isum (fun z => isum (eval u b n i x y (z₀+z)) (Paths.cap b+2)) height

def chunk (u b n x y z₀ height : ℕ) := vec n (row u b n x y z₀ height)
def page (u b n x y : ℕ) := chunk u b n x y 0 (Paths.cap b+2)
def band (u b n x : ℕ) := vec n fun i =>
  isum (fun y => row u b n x y 0 (Paths.cap b+2) i) (Paths.cap b+2)
def whole (u b n : ℕ) := vec n fun i => scan b (eval u b n i)

def add (n : ℕ) (a b : List ℤ) := vec n fun i => a.getD i 0 + b.getD i 0
def sumVec (n : ℕ) (f : ℕ → List ℤ) (d : ℕ) := vec n fun i => isum (fun x => (f x).getD i 0) d

theorem entry (n : ℕ) (f : ℕ → ℤ) (i : ℕ) (hi : i < width n) :
    (vec n f).getD i 0 = f i := by
  simp [vec,List.getD,hi,List.getElem?_eq_getElem]

theorem congrVec {n : ℕ} {f g : ℕ → ℤ} (h : ∀ i < width n, f i = g i) : vec n f = vec n g :=
  List.map_congr_left fun i hi => h i (List.mem_range.mp hi)

theorem pageEq (u b n x y d : ℕ) (hd : d ≤ Paths.cap b+2) :
    page u b n x y = add n (chunk u b n x y 0 d) (chunk u b n x y d (Paths.cap b+2-d)) := by
  apply congrVec
  intro i hi
  simp only [chunk,entry n _ i hi,row,isum_eq,zero_add]
  have e := sum_range_add (fun z => ∑ w ∈ range (Paths.cap b+2), eval u b n i x y z w)
    d (Paths.cap b+2-d)
  rw [Nat.add_sub_of_le hd] at e
  exact e

theorem bandEq (u b n x : ℕ) :
    band u b n x = sumVec n (page u b n x) (Paths.cap b+2) := by
  apply congrVec
  intro i hi
  simp only [page,chunk,entry n _ i hi]

theorem wholeEq (u b n : ℕ) :
    whole u b n = sumVec n (band u b n) (Paths.cap b+2) := by
  apply congrVec
  intro i hi
  simp only [band,entry n _ i hi,row,scan,zero_add]

theorem roleSlot (r : ℕ) (hr : usedRole r) :
    slotRole r < 5 ∧ bundleRole .free (8*slotRole r)=r := by
  rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem single (u b n : ℕ) :
    (whole u b n).getD (5 * min 4 n) 0 =
      Uniform2754.Small.Digits.result u b n 0 0 0 := by
  rw [whole,entry _ _ _ (by unfold width;omega),sparseFusedEq _ _ _ _ _ _ (Or.inl rfl)]
  simp [eval,slot]

theorem marked (u b n k t r : ℕ) (hr : usedRole r) (ht : t < 4) (h : n = k+(t+1)) :
    (whole u b n).getD (5*t+slotRole r) 0 =
      Uniform2754.Small.Digits.result u b k t 1 r := by
  obtain ⟨a,c⟩ := roleSlot r hr
  have hlt : 5*t+slotRole r < 5 * min 4 n := by omega
  have q : slot n (5*t+slotRole r) = (k,t,1,r) := by
    rw [slot,if_neg hlt.ne,show (5*t+slotRole r)/5=t by omega,
      show (5*t+slotRole r)%5=slotRole r by omega,c,show n-(t+1)=k by omega]
  rw [whole,entry _ _ _ (by unfold width;omega),sparseFusedEq _ _ _ _ _ _ hr]
  simp [eval,q]

theorem ordinary (u b n k t : ℕ) (ht : t < 4) (h : n = k+(t+1)) :
    (whole u b n).getD (5*t) 0 =
      Uniform2754.Small.Digits.result u b k (t+1) 0 0 := by
  rw [zeroRole]
  exact marked u b n k t 0 (Or.inl rfl) ht h

#print axioms marked
#print axioms wholeEq
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Spill.Batch
