import LateDirectBankDetail
import Uniform2754ChainLateProofSatPooled
import Uniform2754ChainFootprintGatherSource

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric.Lookup
open Finset Sparse _root_.Uniform2754.LateProduct.Fast
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

def combined (f k d : ℕ) (i o : Bool) (s : ℕ) :=
  let p := Gather.boundPair (Bank.width f) (Bank.block f) 28 d i o
  Gather.read 28 k s p.1 p.2

def poolColumn (T : Bank.Table) (f d : ℕ) (i o : Bool) :=
  Bank.every (fun k => Bank.check T (Bank.pool f k d i o) (combined f k d i o) (k+d+1)) (29-d)

def Pooled (T : Bank.Table) :=
  ∀ f, 1 ≤ f → f ≤ 5 → ∀ d, d ≤ 28 → ∀ i o, poolColumn T f d i o = true

def merged (T : Bank.Table) (f k d : ℕ) (i : Bool) (Q : Page) :=
  let a := fun o s => times (Bank.read T (Bank.pool f k d i o) s) (Q.pool o s)
  total (fun s => a true s + a false s) (k+d+1)

theorem same_pool {u b k d : ℕ} (hu : Width u) (h : k+d ≤ 28) (i : Bool) (Q : Page) :
    pooledDot (Direct.deck u b) k d i Q =
      pooledDot (Direct.deck (Bank.width (Bank.index u b)) (Bank.block (Bank.index u b))) k d i Q := by
  rw [← pooledDotEq, ← pooledDotEq]
  refine sum_congr rfl fun e he => congrArg (fun z => d.choose e * z) ?_
  have el : e+(d-e) = d := Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp he))
  have eq (v c : ℕ) : applyPacked (Direct.deck v c) 0 28 k d i (fun o _ s => Q.pool o s) e =
      dot v c k e (d-e) i (fun o _ s => Q.pool o s) := by
    rw [dot_eq _ _ _ _ _ _ _ (by omega), el]
  rw [eq, eq]
  simp only [dot, Direct.rate, Bank.representative hu b]

theorem merged_le {T : Bank.Table} {f k d : ℕ} (tests : Pooled T)
    (hl : 1 ≤ f) (hr : f ≤ 5) (h : k+d ≤ 28) (i : Bool) (Q : Page) :
    pooledDot (Direct.deck (Bank.width f) (Bank.block f)) k d i Q ≤ merged T f k d i Q := by
  simp only [merged, pooledDot, total_eq, times_eq, Fintype.sum_bool]
  refine sum_le_sum fun s hs => ?_
  have le (o : Bool) :
      Blend.combine (Direct.deck (Bank.width f) (Bank.block f)) 28 k d i o s ≤
        Bank.read T (Bank.pool f k d i o) s := by
    have ok := tests f hl hr d (by omega) i o
    unfold poolColumn at ok
    have hh := Bank.checked (Bank.every_ok ok k (by omega)) s (mem_range.mp hs)
    dsimp only [combined] at hh
    rw [Gather.combined i o (Direct.agrees _ _) h (Nat.le_of_lt_succ (mem_range.mp hs))] at hh
    exact hh
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (le true)) (Nat.mul_le_mul_right _ (le false))

def pool (T : Bank.Table) (u b n : ℕ) (Q : Page) (i : Bool) (k c : ℕ) :=
  if b = 0 then tail u b n Q i k c else
  let L := Packed.pool u b n k (n-k)
  total (fun d => if c ≤ d then
    times (Blend.weight u b n k L d) (merged T (Bank.index u b) k d i Q) else 0) (n-k+1)

theorem pool_le {T : Bank.Table} {u n : ℕ} (tests : Pooled T) (hu : Width u) (hn : n ≤ 28)
    (b : ℕ) (Q : Page) (i : Bool) (k c : ℕ) (hk : k ≤ n) :
    high u b n (Direct.deck u b) Q i k c ≤ pool T u b n Q i k c := by
  unfold pool
  split
  · exact le_of_eq (tail_eq hu hn Q i k c hk).symm
  rename_i hb
  let v := fun d => merged T (Bank.index u b) k d i Q
  obtain ⟨len,sym⟩ := Blend.pool_shape u b n k (n-k) (by omega)
  have size : (Packed.pool u b n k (n-k)).length ≤ n := by rw [len]; omega
  obtain ⟨coef,zero⟩ := Blend.coeff_spec n _ size sym
  rw [len] at zero
  let w := fun d => Blend.weight u b n k (Packed.pool u b n k (n-k)) d
  simp only [high, poolRowsSum u b n (Direct.deck u b) Q i k _ coef, min_self, total_eq, times_eq]
  have test (d : ℕ) (hd : d ≤ n-k) (_ : c ≤ d) :
      w d * pooledDot (Direct.deck u b) k d i Q ≤ w d * v d * 1 := by
    rw [mul_one, same_pool hu (by omega)]
    exact Nat.mul_le_mul_left _ (merged_le tests (by unfold Bank.index; split_ifs <;> omega)
      (by unfold Bank.index; split_ifs <;> omega) (by omega) i Q)
  have hz (d : ℕ) (hd : d ≤ n) (h : n-k < d) :
      w d * pooledDot (Direct.deck u b) k d i Q = 0 := by
    simp only [w, Blend.weight, zero d hd h, zero_mul]
  simpa only [w, v, mul_one] using suffixBound _ n c (n-k) 1 (fun d => w d * v d) hz test

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric.Lookup
