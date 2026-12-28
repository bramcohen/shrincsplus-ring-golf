import LateDirectSumRun
import LateDirectGridRead
import LateDirectClose

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric.Diagonal
open Finset Ending Lookup _root_.Uniform2754.LateProduct.Fast
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 15000

theorem front_read (F : Bank.Table) (f n k : ℕ) (i : Bool) (J : TailTable) (d e : ℕ) :
    Bank.Run.Ends.front F f n k i J d e = piece J (readFine F f k i) n k e (d-e) := by
  simp only [Bank.Run.Ends.front,piece,terminalDot,readFine,Bank.Run.slice_eq,total_eq_run,
    times_eq,total_eq]
  split
  · refine congrArg₂ (· + ·) (sum_congr rfl ?_) (sum_congr rfl ?_)
    all_goals
      intro s hs
      rw [Nat.mod_eq_of_lt (mem_range.mp hs)]
  rfl

theorem mass_read (k d : ℕ) : Bank.Run.Ends.mass k d = Ending.Mass.ceiling k d := by
  simp only [Bank.Run.Ends.mass,total_eq_run,total_eq,Ending.Mass.ceiling,Ending.Mass.subtotal,
    Ending.Mass.fee]

theorem back_read (P : Bank.Table) (f n k : ℕ) (i : Bool) (J : TailTable) (V : ℕ → ℕ) (d : ℕ) :
    Bank.Run.Ends.back P f n k i J V d = large P f n k i J V d := by
  simp only [Bank.Run.Ends.back,large,mass_read]
  split
  · rename_i h
    have no : ¬(f = 9 ∧ 9 ≤ k+d) := by omega
    simp only [pooled,charge,if_neg no,Bank.Run.slice_eq,total_eq_run,times_eq]
  rfl

variable {L : List Packed.Pair} {n : ℕ}

theorem lower_read (F : Bank.Table) (f b k c : ℕ) (i : Bool) (J : TailTable)
    (g : ℕ → ℕ → ℕ) (len : L.length ≤ n) (hg : ∀ x y, g x y = Packed.value L x y) :
    Bank.Run.Ends.lower F f b n k c i J g =
      triangle 16 b n k L c (piece J (readFine F f k i) n k) := by
  let bits := (Packed.value L 1 1).log2+1
  have cap : Packed.value L 1 1 < 2^bits := Nat.lt_log2_self
  simp only [Bank.Run.Ends.lower,Bank.Run.arg_eq,Bank.Run.low,total_eq_run,total_eq,
    hg,pow_mul 2 ((Packed.value L 1 1).log2+1),Twin.times,front_read,Twin.row]
  refine sum_congr rfl fun d hd => ?_
  obtain ⟨dn,dm⟩ := lt_min_iff.mp (mem_range.mp hd)
  refine congrArg (_ * ·) (sum_congr rfl fun e he => ?_)
  have ed := Nat.le_of_lt_succ (mem_range.mp he)
  rw [Twin.coefficient len ed (Nat.le_of_lt_succ dn) dm cap rfl]

theorem upper_read (P : Bank.Table) (f b k c : ℕ) (i : Bool) (J : TailTable)
    (V g : ℕ → ℕ) (len : L.length ≤ n) (hg : ∀ x, g x = Packed.value (lift L) x 0) :
    Bank.Run.Ends.upper P f b n k c i J V g = suffix 16 b n k L c (large P f n k i J V) := by
  have cap : Packed.value (lift L) 1 0 < 2^((Packed.value (lift L) 1 0).log2+1) :=
    Nat.lt_log2_self
  simp only [Bank.Run.Ends.upper,Bank.Run.arg_eq,total_eq_run,total_eq,hg,Twin.times,
    back_read,suffix,Sparse.Blend.weight]
  refine sum_congr rfl fun d hd => ?_
  rw [Twin.univariate len (Nat.le_of_lt_succ (mem_range.mp hd)) cap rfl] <;> rfl

theorem wide_read (b n k r E : ℕ) :
    Bank.Run.Ends.wide b n k r E = Packed.value (lift (Packed.pool 16 b n k r)) E 0 := by
  have eq (L : List Packed.Pair) :
      Packed.value (lift L) E 0 = Twin.product true E 0 L := by
    simp only [Packed.value,lift,Twin.product,List.map_map]
    rfl
  rw [eq]
  simp only [Packed.pool,Twin.append,Twin.replicate,Bank.Run.Ends.wide]
  rfl

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric.Diagonal
