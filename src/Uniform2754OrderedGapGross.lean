import Uniform2754OrderedGapBitSplit
import Uniform2754OrderedGapJoinStep
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
open Contacts Paths Batch Finset _root_.Alias29 _root_.Alias29.PairLite
open _root_.Uniform2754.Small.Packed.Columns
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 15000

variable {s m n u a : ℕ} {i : Bool} {w : Paired.Window}
    {v : ℕ → ℕ} {A : ℕ → ℕ → ℕ} {W : ℕ → Paired.Window}



def gross (k X r : ℕ) :=
  let j := Book.offset k r
  let l := 2*(k+r+1)
  _root_.Uniform2754.Small.Packed.Columns.piece X j l + _root_.Uniform2754.Small.Packed.Columns.piece X (j+l) l

private theorem by_four (f : ℕ → ℕ) (j l : ℕ) :
    (∑ i ∈ range (4*l), f (j+i)) =
    ∑ d ∈ range l, ∑ z : Port, f (j+4*d+2*z.1.toNat+z.2.toNat) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ]
    simp only [Fintype.sum_prod_type,Fintype.sum_bool,sum_range_succ,sum_range_zero,
      Bool.toNat_true,Bool.toNat_false,mul_one,mul_zero,zero_add,add_zero,←add_assoc]
    ring

theorem gross_sized {k X r : ℕ} (x : Sized (Book.offset k m) X)
    (hr : r < m) (lim : k+m ≤ 25) (pop : k+m ≤ n+1) :
    gross k X r = ∑ z : Port, ∑ d ∈ range (n+1), amount k X r z d := by
  have t := (Book.increasing k).monotone hr
  rw [Book.step] at t
  let j := Book.offset k r
  let l := 2*(k+r+1)
  have hl : l ≤ 50 := by unfold l; omega
  have h : j+l+l ≤ Book.offset k m := by unfold j l; omega
  change _root_.Uniform2754.Small.Packed.Columns.piece X j l + _root_.Uniform2754.Small.Packed.Columns.piece X (j+l) l = _
  rw [x.sum (j:=j) hl (by omega),x.sum hl h]
  simp only [add_assoc j l]
  rw [←sum_range_add,show l+l=4*(k+r+1) by unfold l;omega,
    by_four,sum_comm]
  refine sum_congr rfl fun z _ => ?_
  have a : (range (n+1)).filter (fun d => d ≤ k+r) = range (k+r+1) := by
    ext d
    simp only [mem_filter,mem_range]
    omega
  simp only [amount,←sum_filter,a,Book.port,j]

theorem gross_eq {k X Y r : ℕ} (x : Room (Book.offset k m) X) (y : Room (Book.offset k m) Y)
    (hr : r < m) (lim : k+m ≤ 25) (pop : k+m ≤ n+1) :
    gross k (X+Y) r = ∑ z : Port, ∑ d ∈ range (n+1), amount k (X+Y) r z d :=
  gross_sized (x.sized y) hr lim pop

#print axioms gross_eq

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
