import Uniform2754IncompleteForestEval
import Uniform2754IncompleteForestPolynomial
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Forest

open _root_.Uniform2754.ForestEval (tiles evalTwo)

theorem tiles_eq (L : ℕ) : (tiles L).toFinset = slotsHere L 2 := by
  ext z
  obtain ⟨i,x⟩ := z
  rw [List.mem_toFinset,slotsMem]
  simp only [tiles,List.mem_append,List.mem_map,List.mem_range,Prod.mk.injEq]
  constructor
  · rintro (⟨n,hn,rfl,rfl⟩ | ⟨n,hn,rfl,rfl⟩) <;> norm_num [size] <;> omega
  rintro ⟨hi,hx,ub⟩
  interval_cases i
  · left
    norm_num [size] at ub
    exact ⟨x.toNat,by omega,rfl,by omega⟩
  right
  norm_num [size] at ub
  exact ⟨x.toNat,by omega,rfl,by omega⟩

theorem eval_eq (L : ℕ) (hl : L ≤ 8) (gap : ℤ) (x c : ℕ) (l y : ℤ) (need : Bool) :
    packed L 2 gap (fun i => i.1) x c l y need = evalTwo L gap x c l y need := by
  have nodup : ∀ n < 9, (tiles n).Nodup := by decide +kernel
  induction c generalizing l y need with
  | zero => rfl
  | succ c ih =>
    rw [packed,evalTwo]
    split
    · rename_i stop
      apply sum_eq_zero
      intro z hz
      exact (not_lt.mpr stop (mem_filter.mp hz).2.1).elim
    · rename_i cont
      rw [moves,sum_filter,←List.sum_toFinset _ (nodup L (by omega)),tiles_eq]
      apply sum_congr rfl
      intro z _
      have lt : y+gap < (L:ℤ)*size 2 := lt_of_not_ge cont
      simp only [lt,true_and,ih]
      rfl

#print axioms eval_eq
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
