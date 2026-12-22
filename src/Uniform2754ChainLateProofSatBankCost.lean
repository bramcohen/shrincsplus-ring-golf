import Uniform2754ChainLateProofSatBank
import Uniform2754ChainLateProofSatPlan

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
open Finset Contacts Paths Batch
noncomputable section
set_option maxHeartbeats 1800000
namespace Bank

def totals (B : Bank) (t : Table) (addr : ℕ → ℕ → ℕ) (p : BatchPlan) (u b k G : ℕ) :=
  let m := p.top+1
  let D := den u b
  let v := fun d => B.read t k d (addr d)
  let C := _root_.Uniform2754.DirectKernel.assemble p.bits p.top D (16*radix b) (_root_.Uniform2754.DirectKernel.fetch t.bits k t.count p.pick v)
  _root_.Uniform2754.DirectKernel.grab p.bits (m*m) G (C * _root_.Uniform2754.DirectKernel.packCodes p.bits m (D/2048) (num u b) G p.codes)

theorem totals_eq {B : Bank} {t : Table} {V : Page} {k : ℕ} {addr : ℕ → ℕ → ℕ}
    (p : BatchPlan) (u b G : ℕ) (ok : B.Correct V)
    (h : ∀ d ≤ p.top, B.Matches t k d (addr d)) :
    B.totals t addr p u b k G = t.totals V p.pick p.bits p.top u b k G p.codes := by
  unfold totals Table.totals Table.splits
  simp only [_root_.Uniform2754.DirectKernel.assemble,_root_.Uniform2754.DirectKernel.descending_eq]
  congr 2
  refine sum_congr rfl fun d hd => ?_
  simp only [_root_.Uniform2754.DirectKernel.fetch, read_eq ok (h d (Nat.le_of_lt_succ (mem_range.mp hd)))]

#print axioms totals_eq
end Bank
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
