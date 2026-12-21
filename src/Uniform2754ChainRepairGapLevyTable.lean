import Uniform2754ChainRepairGapLevyStep

namespace Uniform2754.Levy
set_option maxHeartbeats 3000000

def count (R : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => count R j + (R*2^j+1)

def table (R h d : ℕ) : ℕ → List ℕ
  | 0 => [trim d 1]
  | j+1 =>
    let a := table R h d j
    (List.range 74).map fun k =>
      addClass d (R*2^j+1) (2^(h-j)) (fun i => a.getD i 0) k

theorem table_step (R h d j k : ℕ) (hk : k ≤ 73) :
    (table R h d (j+1)).getD k 0 =
      addClass d (R*2^j+1) (2^(h-j)) (fun i => (table R h d j).getD i 0) k := by
  have hlt : k < 74 := by omega
  simp [table,List.getD_eq_getElem?_getD,hlt]

def high (R h d : ℕ) (row : List ℕ) (k : ℕ) :=
  binom (count R h) k - trim d (row.getD k 0) % (radix-1)

def bill (R h d n : ℕ) (row : List ℕ) :=
  ∑ k ∈ Finset.range (n+1), n.descFactorial k * high R h d row k * 2048^(n-k)

def check (R h : ℕ) :=
  (List.range 74).all (fun k => decide (binom (count R h) k < radix-1))

theorem check_read {R h : ℕ} (hc : check R h = true) {k : ℕ} (hk : k ≤ 73) :
    (count R h).choose k < radix-1 := by
  have ht := List.all_eq_true.mp hc k (List.mem_range.mpr (by omega))
  simpa [binom_eq] using ht

end Uniform2754.Levy
