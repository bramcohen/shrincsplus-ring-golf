import Alias29ContactsPairKernelVectorEq
import Uniform2754ChainOrderedProofNativeAfterSheet
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Contract
open Contacts Paths Finset Batch Ending
open scoped Classical
noncomputable section
set_option maxHeartbeats 850000
set_option Elab.async false
set_option maxRecDepth 20000
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open _root_.Alias29.PairLite (forward seriesAcc)
open Ending.Invoice

theorem takeForward (bits h m : ℕ) (v : ℕ → ℕ) (hm : h ≤ m) (z : ∀ i < m,v i < 2^bits) :
    forward bits v m >>> (bits*(m-h))=forward bits v h := by
  induction m with
  | zero =>
    rw [show h=0 by omega]
    simp
  | succ m ih =>
    by_cases eq : h=m+1
    · rw [eq];simp
    have he := ih (by omega) (fun i hi => z i (by omega))
    rw [forward,Nat.shiftLeft_eq,show m+1-h=1+(m-h) by omega,mul_add,mul_one,
      Nat.shiftRight_eq_div_pow,pow_add,←Nat.div_div_eq_div_mul,mul_comm (forward bits v m),
      Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt (z _ (by omega)),zero_add]
    rw [Nat.shiftRight_eq_div_pow] at he
    exact he

variable {n : ℕ} {p : Fin 44} {H : Caps n p}
def diagonal (P : Pool H) (t s : ℕ) := digit 512 P.data (s*(n+1)+(t-s))

theorem diagonalLT (P : Pool H) (t s : ℕ) : diagonal P t s < 2^768 := by
  unfold diagonal digit
  rw [Nat.shiftLeft_eq,one_mul]
  exact (Nat.mod_lt _ (by positivity : 0<2^512)).trans_le
    (Nat.pow_le_pow_right (by decide) (by decide : 512≤768))

def lineSize (n : ℕ) := 768*(n+2)

def diagPack (P : Pool H) :=
  (List.range (n+1)).foldr (fun t B =>
    _root_.Alias29.FastRows.acc (diagonal P t) (n+1) + (forward 768 (diagonal P t) (n+1) <<< 768)
      + (B <<< lineSize n)) 0

structure Reverse (P : Pool H) where
  data : ℕ
  checked : ∀ t∈range (n+1),
    digit (lineSize n) data t % (2^768) = _root_.Alias29.FastRows.acc (diagonal P t) (n+1) ∧
    digit (lineSize n) data t >>> 768 = forward 768 (diagonal P t) (n+1)

macro "saveReverse " P:ident : term =>
  `(Reverse.mk (P:=$P) (pageLiteral (diagPack $P)) (by decide +kernel))

variable {P : Pool H}

def lead (A : Reverse P) (a r : ℕ) :=
  let t := min n (a+r)
  (digit (lineSize n) A.data t >>> 768) >>> (768*(n-a))

def maxWeight (A : Reverse P) (a r : ℕ) :=
  digit (lineSize n) A.data (min n (a+r)) % (2^768)

theorem diagEq (P : Pool H) (a r s : ℕ) (h : a≤n) (hs : s≤a) :
    diagonal P (min n (a+r)) s=chargePool P r false a s := by
  unfold chargePool
  dsimp only
  rw [if_pos (by omega : s≤n),coarseCount,show min (n-s) (a-s+r)=min n (a+r)-s by omega]
  rfl

theorem leadEq (A : Reverse P) (a r : ℕ) (h : a≤n) :
    lead A a r = forward 768 (chargePool P r false a) (a+1) := by
  have lt : min n (a+r)∈range (n+1) := mem_range.mpr (by omega)
  unfold lead
  dsimp only
  rw [(A.checked _ lt).2, show n-a=n+1-(a+1) by omega,
    takeForward _ _ _ _ (by omega) (fun i _ => diagonalLT ..)]
  generalize he : a+1=m
  have hm : m≤a+1 := by omega
  clear he
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [forward,forward,diagEq _ _ _ _ h (by omega),ih (by omega)]

theorem maxWeightLE (A : Reverse P) (a r : ℕ) (h : a≤n) :
    _root_.Alias29.FastRows.acc (chargePool P r false a) (a+1) ≤ maxWeight A a r := by
  have lt : min n (a+r)∈range (n+1) := mem_range.mpr (by omega)
  rw [maxWeight,(A.checked _ lt).1,seriesAcc,seriesAcc]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset (range_mono (show a+1≤n+1 by omega)))
  refine le_of_eq (sum_congr rfl fun i hi => ?_)
  exact (diagEq P a r i h (Nat.le_of_lt_succ (mem_range.mp hi))).symm

set_option maxHeartbeats 200000000
#print axioms maxWeightLE
#print axioms leadEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Contract
