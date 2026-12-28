import LateDirectAtomRows

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending.AffineRows
open Contacts Paths Finset Batch
open _root_.Alias29 _root_.Alias29.CDF RapidRank
open _root_.Uniform2754.LateProduct.Fast.Bank
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000

theorem add_list (F : ℕ → Atoms.Atom) (G : Atoms.Atom → ℕ) (n : ℕ) :
    Run.total (fun r => G (F r)) n = (((List.range n).map F).map G).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Run.succ,ih,List.range_succ]
    simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,
      List.sum_nil,add_zero]

variable {D : Atoms.BankData} {c : ℕ}

theorem part_eq (i a j neg : Bool) (e l R T L : ℕ) :
    Atoms.part D c i a j neg e l R T L = value i a j e l R T L (Atoms.list D c a j neg) := by
  simp only [Atoms.part,Run.arg_eq,value,Atoms.list]
  split
  · next h => rw [h,zero_mul]
  rw [add_list]

theorem component (hc : c < 3) (ok : Agrees D c) (i a j neg : Bool) (e l R T L : ℕ)
    (ha : a = true → 1 ≤ c) (hj : j = true → 2 ≤ c) :
    (shortTotal 8 c (fun t => if t then l else e) R T L neg
        ![i,a,j,false] ![a,j,false,false]).toNat =
      Atoms.part D c i a j neg e l R T L := by
  rw [part_eq,ok a j neg ha hj,short hc,Int.toNat_natCast]

theorem batch_eq (hc : c < 3) (ok : Agrees D c) (i o neg : Bool) (e l R T L : ℕ) :
    batchSum 8 c (fun t => if t then l else e) R T L i o neg =
      Atoms.batch D c i o neg e l R T L := by
  rw [fastBatchEq]
  interval_cases c <;> cases o <;>
    simp [fastBatch,trio,flagWord,fitWord,Atoms.batch,component hc ok,add_assoc]

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending.AffineRows
