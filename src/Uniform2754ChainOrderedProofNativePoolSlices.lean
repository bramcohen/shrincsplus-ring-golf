import Uniform2754ChainOrderedProofNativeAfterSheet
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Contract
open Contacts Paths Finset Batch Ending
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
variable {n : ℕ} {p : Fin 44} {H : Caps n p}

def tile (H : Caps n p) (j : ℕ) :=
  let s := j/(n+1)
  let z := j%(n+1)
  if s+z ≤ n then point H s z else 0

structure Slice (H : Caps n p) (m : ℕ) where
  data : ℕ
  checked : ∀ j ∈ range m, digit 512 data j=tile H j

def Slice.zero (H : Caps n p) : Slice H 0 := ⟨0,by simp⟩

def Slice.add {m : ℕ} (pre : Slice H m) (count : ℕ) :=
  pre.data + ((List.range count).foldr (fun i A =>
    tile H (m+i) + (A <<< 512)) 0 <<< (512*m))

def Slice.next {m : ℕ} (pre : Slice H m) (count v : ℕ)
    (prior : v % 2^(512*m) = pre.data % 2^(512*m))
    (fresh : ∀ i ∈ range count, digit 512 v (m+i)=tile H (m+i)) :
    Slice H (m+count) where
  data := v
  checked j hj := by
    rw [mem_range] at hj
    by_cases small : j < m
    · rw [←pre.checked j (mem_range.mpr small)]
      have cut (a : ℕ) : digit 512 (a % 2^(512*m)) j = digit 512 a j := by
        simp only [digit,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,one_mul]
        have e : 512*m=512*j + 512*(m-j) := by omega
        rw [e,pow_add, Nat.mod_mul_right_div_self]
        exact Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (by omega))
      rw [←cut v,prior,cut]
    · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt small)
      exact fresh i (mem_range.mpr (by omega))

def Slice.close (B : Slice H ((n+1)*(n+1))) : Pool H where
  data := B.data
  checked s hs z hz := by
    rw [mem_range] at hs hz
    have hlt : z < n+1 := by omega
    have lt : s*(n+1)+z < (n+1)*(n+1) := by
      calc
        _ < (s+1)*(n+1) := by rw [Nat.succ_mul]; omega
        _ ≤ _ := Nat.mul_le_mul_right _ hs
    rw [tab,B.checked _ (mem_range.mpr lt),tile,Nat.mul_comm s (n+1),Nat.mul_add_div (by omega : 0<n+1)]
    simp [Nat.div_eq_of_lt hlt,Nat.add_mod,Nat.mod_eq_of_lt hlt,show s+z≤n by omega]

macro "sliceNext " pre:ident cnt:num : term =>
  `(Slice.next $pre $cnt (pageLiteral (Slice.add $pre $cnt)) (by decide +kernel) (by decide +kernel))

#print axioms Slice.next
#print axioms Slice.close
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Contract
