import Uniform2754ChainPrefixProofRewind
import Uniform2754ChainPrefixProofFineCost

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000

namespace Exact
open Packed
structure Sheet where
  units : ℕ
  table : Table

def read (T : Sheet) := decode T.units T.table

def step (u n a : ℕ) (T : Sheet) : Sheet where
  units := Packed.scale u a n T.units
  table := fun i j w =>
    Packed.branch u a n w.k (detail u a n w) (fineSum u a n w i j T.table)

theorem step_eq {u n a : ℕ} (hu : Width u) (T : Sheet)
    (i j : Bool) (w : Window) (hw : w.k+w.x+w.y+w.z ≤ n) :
    schedule (Fine.grid n u a w) (localPrice u a n w i j (read T)) 0 0 =
      read (step u n a T) i j w := by
  have hd := denPos hu a
  have len := fineSize u a n w hw
  rw [←detailEq u a n w hd,List.length_map] at len
  rw [←detailEq u a n w hd]
  exact branchEq u a n w.k T.units (detail u a n w) (fineSum u a n w i j T.table)
    (localPrice u a n w i j (read T)) hd (by omega) (fineEq u a n w i j T.table T.units)

variable (u n : ℕ) (b : Fin 11) (T : Sheet)

def back : ℕ → Sheet
  | 0 => T
  | t+1 => step u n (b.val-(t+1)) (back t)

def values (a : ℕ) := read (back u n b T (b.val-a))

theorem rows (hu : Width u) : Fine.GridRows u n b (values u n b T) := by
  intro a ha i j w hw
  unfold values
  rw [show b.val-a=b.val-(a+1)+1 by omega,back,
    show b.val-(b.val-(a+1)+1)=a by omega]
  exact (step_eq hu _ i j w hw).le

theorem final_value : values u n b T b.val = read T := by
  rw [values,Nat.sub_self,back]

#print axioms rows
end Exact
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed
