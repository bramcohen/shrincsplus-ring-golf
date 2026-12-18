import TrioEncode
namespace Short2755.Primary.Trio.Joint
open Finset ShrincsGolfCandidate.CodeW
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open RootPrice Rank
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
noncomputable section

def offset (r : ℕ) := ∑ k ∈ range r, width 16 k
theorem nextOffset (r : ℕ) : offset (r+1) = offset r + width 16 r := sum_range_succ _ _
theorem endOffset : offset 14 = 44 := (sizes.2.2 16 (by simp)).2.1
theorem offLe {r : ℕ} (h : r ≤ 14) : offset r ≤ 44 := by
  rw [←endOffset]
  exact sum_le_sum_of_subset (range_mono h)

def read (p : Path) (k : ℕ) := (wire p).val / 2^(44-k)
def chunk (p : Path) (r : ℕ) := p.1.val%16 * 2^(offset r) + bits (U:=16) (underlying p) r
theorem chunkNext (p : Path) (r : ℕ) :
    chunk p (r+1) = chunk p r * 2^(width 16 r) + label (U:=16) (underlying p) r := by
  unfold chunk
  rw [nextOffset,pow_add,bits]
  ring

theorem quotient (p : Path) {x y : ℕ} (h : x+y ≤ 44) :
    read p (x+y) / 2^y = read p x := by
  unfold read
  rw [Nat.div_div_eq_div_mul,←pow_add,show 44-(x+y)+y=44-x by omega]

theorem unpack (p : Path) {r : ℕ} (hr : r ≤ 14) :
    read p (offset r) = chunk p r := by
  induction hr using Nat.decreasingInduction with
  | self => rw [read,chunk,endOffset]; simp [wire,encode,underlying]
  | of_succ r h ih =>
    have hi := offLe h
    rw [nextOffset] at hi ih
    rw [←quotient p hi,ih,chunkNext,Nat.mul_comm (chunk p r),Nat.mul_add_div (by positivity),
      Nat.div_eq_of_lt (RootPrice.fits (U:=16) (underlying p) r),add_zero]

theorem low (p : Path) {r : ℕ} (hr : r < 14) :
    read p (offset (r+1)) % 2^(width 16 r) = (tag p 0).leaf (code 16 r) := by
  rw [unpack p hr,chunkNext,Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt
    (RootPrice.fits (U:=16) (underlying p) r)]
  let s : Fin 14 := ⟨code 16 r,early 16 hr⟩
  have e : (tag p 0).lf s.castSucc = p.2 s := by
    simp only [tag,Terminal.attach,Fin.snoc_castSucc]; rfl
  rw [label,dif_pos (early 16 hr),Choice.leaf,dif_pos (show code 16 r < 15 by have := s.isLt; exact Nat.lt_succ_of_lt this)]
  exact (congrArg Fin.val e).symm

theorem wireBit (p : Path) {r d : ℕ} (hr : r < 14) (hd : d < width 16 r) :
    Whole2049.bit (tag p 0) (code 16 r) d = read p (offset r+d+1)%2 := by
  unfold Whole2049.bit
  rw [←low p hr]
  change read p _ % 2^(width 16 r) / 2^(width 16 r - (d+1)) % 2 = _
  let n := width 16 r - (d+1)
  have a : n + (d+1) = width 16 r := by unfold n; omega
  have b : offset r+d+1+n = offset (r+1) := by rw [nextOffset]; omega
  have q := quotient p (show offset r+d+1+n ≤ 44 by rw [b]; exact offLe hr)
  rw [b] at q
  rw [show (2:ℕ)^(width 16 r) = 2^n * 2^(d+1) by rw [←pow_add,a],
    Nat.mod_mul_right_div_self,q]
  exact Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega))
#print axioms wireBit
end
end Short2755.Primary.Trio.Joint
