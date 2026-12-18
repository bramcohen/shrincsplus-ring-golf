import Uniform2754SmallDigits
namespace Uniform2754.Small.Digits
open Finset Alias29.Radix ChainActive
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option exponentiation.threshold 50000

def raw (s n : ℕ) (I : Integral) (a c j : ℕ) : ℤ :=
  if a+c ≤ s then
    if j=0 then ∑ l ∈ range 12, I ∅ a c l
    else ChainActive.signed s n I a c (j-1)
  else 0

def combine (s n : ℕ) (I : Integral) : ℤ :=
  ∑ c ∈ range (s+1),
    (∑ a ∈ range (s+1),
      (∑ j ∈ range 13, raw s n I a c j * base^j) * cell^a) * ((cell:ℤ)^(s+1))^c

theorem read_eq {s n : ℕ} {I : Integral} {M : Matrix}
    (ok : Checked s n I M) (a c j : ℕ) (hj : j<13) :
    raw s n I a c j = (digits s M a c j:ℤ) := by
  by_cases ac : a+c ≤ s
  · cases j with
    | zero => simpa [raw,digits,ac] using (ok a c ac).1
    | succ j => simpa [raw,digits,ac] using (ok a c ac).2 j (by omega)
  simp [raw,digits,ac]

theorem matched {s n : ℕ} {I : Integral} {M : Matrix} (ok : Checked s n I M) :
    combine s n I = (pack s M:ℤ) := by
  simp only [combine,pack,encode,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow]
  apply sum_congr rfl;intro c _
  apply congrArg (· * ((cell:ℤ)^(s+1))^c)
  apply sum_congr rfl;intro a _
  apply congrArg (· * (cell:ℤ)^a)
  apply sum_congr rfl;intro j hj
  rw [read_eq ok a c j (mem_range.mp hj)]

theorem verified {s n : ℕ} {I : Integral} {M : Matrix}
    (phys : ∃ N, Checked s n I N ∧ ∀ a c j, N a c j < 2^256)
    (hm : Sized s M) (chk : combine s n I = (pack s M:ℤ)) :
    Checked s n I M := by
  obtain ⟨N,ok,ns⟩ := phys
  have h := packUnique (s:=s) (M:=N) (fun a c _ j _ => ns a c j) hm
    (Int.ofNat_inj.mp ((matched ok).symm.trans chk))
  intro a c ac
  have z : ∑ j ∈ range 12, N a c (j+1) = ∑ j ∈ range 12, M a c (j+1) := by
    apply sum_congr rfl; intro j hj
    exact h a c ac _ (Nat.succ_lt_succ (mem_range.mp hj))
  constructor
  · rw [(ok a c ac).1,z,h a c ac 0 (by decide)]
  intro j hj
  rw [(ok a c ac).2 j hj,h a c ac _ (by omega)]

#print axioms verified
end
end Uniform2754.Small.Digits
