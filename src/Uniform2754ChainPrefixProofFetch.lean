import Uniform2754ChainPrefixProofKernel
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel
open Contacts Paths Finset _root_.Alias29 _root_.Alias29.Radix RapidRank
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 14000


variable (u b e l L : ℕ) (i out : Bool) (tag : Fin 3)

def radixFor := matrix u b e l 1 1 L i out tag.val + 1

theorem smaller (k : ℕ) (hk : k ≤ L) :
    channelEval u b k (lanes e l) i out tag 1 < radixFor u b e l L i out tag := by
  rw [radixFor,matrixEq,poly]
  simp only [one_pow,mul_one,Nat.lt_succ_iff]
  exact single_le_sum (f:=fun x => channelEval u b x (lanes e l) i out tag 1)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le hk))

def slab :=
  let R := radixFor u b e l L i out tag
  matrix u b e l R (R^(L+e+l+1)) L i out tag.val

def fetch (k s : ℕ) :=
  let R := radixFor u b e l L i out tag
  unpack R (unpack (R^(L+e+l+1)) (slab u b e l L i out tag) k) s

theorem fetchEq (k s : ℕ) (hk : k ≤ L) (hs : s ≤ k+e+l) :
    fetch u b e l L i out tag k s = channel u b k (lanes e l) i out s tag := by
  let R := radixFor u b e l L i out tag
  have h : 1 ≤ R := Nat.succ_pos _
  have eq := matrixRead u b e l R (R^(L+e+l+1)) L i out tag k hk h le_rfl
    (smaller u b e l L i out tag)
  unfold fetch slab
  dsimp only
  rw [eq]
  exact readChannel _ _ _ _ _ _ _ _ _ (smaller u b e l L i out tag k hk)
    (Nat.lt_succ_of_le hs)

theorem separateTags (m : Mask) (P T : ℕ) (F : ℕ → ℕ) :
    marks m P T F = ∑ a : Fin 3, lineItem m P T a * F a.val := by
  by_cases h : m.Nonempty <;> simp [marks,lineItem,h,Fin.sum_univ_succ]

theorem collect (k : ℕ) (hk : k ≤ L) (F : Bool → ℕ → ℕ → ℕ) :
    subtotal u b k (lanes e l) i (fun d a s => F (pending d) a s) =
      ∑ s ∈ range (k+e+l+1), ∑ a : Fin 3, ∑ o : Bool,
        fetch u b e l L i o a k s * F o a.val s := by
  simp only [subtotal,separateTags]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro s hs
  have ht : s ≤ k+e+l := Nat.le_of_lt_succ (mem_range.mp hs)
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  simp_rw [fun o => fetchEq u b e l L i o a k s hk ht,channel,sum_mul]
  rw [sum_comm (s:=(univ : Finset Bool))]
  apply sum_congr rfl
  intro d _
  rw [sum_eq_single (pending d)]
  · rw [if_pos rfl]
  · intro o _ ne;rw [if_neg (Ne.symm ne),zero_mul]
  simp

#print axioms collect
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel
