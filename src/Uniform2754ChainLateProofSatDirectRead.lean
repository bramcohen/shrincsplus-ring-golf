import Uniform2754ChainLateProofSatBankCost

namespace Uniform2754.DirectKernel

theorem directSlot (q L G x g : ℕ) (hl : 0 < L) (hg : g < G) :
    _root_.Uniform2754.DirectKernel.slice (q*L) g (_root_.Uniform2754.DirectKernel.grab q L G x) = _root_.Uniform2754.DirectKernel.slice q ((g+1)*L-1) x := by
  rw [grab_eq _ _ _ _ hl,answersAt _ _ _ _ _ hl hg,Nat.succ_mul, Nat.add_sub_assoc hl]

end Uniform2754.DirectKernel

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Bank
open Finset Contacts Paths Batch
noncomputable section
set_option maxHeartbeats 2000000

def single (B : Bank) (t : Table) (k : ℕ) (addr : ℕ → ℕ → ℕ)
    (pick : ℕ → ℕ) (d e : ℕ) :=
  let L := 4*(k+d+1)
  if e ≤ d ∧ pick d < t.count d then
    _root_.Uniform2754.DirectKernel.slice t.bits ((e+1)*L-1) (B.words (addr d (pick d)) *
      _root_.Uniform2754.DirectKernel.reverseRows t.bits 1 L (d+1) (t.rates d))
  else 0

theorem single_eq {B : Bank} {t : Table} {k top : ℕ} {V : Page} {A : Deck} {i : Bool}
    (addr : ℕ → ℕ → ℕ) (pick : ℕ → ℕ) (ok : B.Correct V)
    (matchOK : ∀ d ≤ top, B.Matches t k d (addr d)) (checked : t.Checked A k top i V)
    (d : ℕ) (hd : d ≤ top) :
    B.single t k addr pick d = t.splits k V pick d := by
  funext e
  simp only [single,Table.splits,_root_.Uniform2754.DirectKernel.fetch]
  split
  · rename_i pass
    obtain ⟨he,hg⟩ := pass
    let L := 4*(k+d+1)
    let v := successors k d V (t.seeds d)
    let f : ℕ → ℕ → ℕ := fun _ => v (pick d)
    let a := t.rates d
    have hl : 0 < L := by unfold L; omega
    have big := _root_.Uniform2754.DirectKernel.gridRead t.bits (fun g q => v g.val q.val) (fun e q => a e.val q.val)
      (fun g q => checked.bound d hd g.val g.isLt q.val q.isLt) (checked.space d hd)
      (_root_.Uniform2754.DirectKernel.grid_eq t.bits (t.count d) L (d+1) v a) ⟨e, Nat.lt_succ_of_le he⟩ ⟨pick d,hg⟩ hl
    have small := _root_.Uniform2754.DirectKernel.gridRead t.bits (fun g q => f g.val q.val) (fun e q => a e.val q.val)
      (fun _ q => checked.bound d hd (pick d) hg q.val q.isLt) (checked.space d hd)
      (_root_.Uniform2754.DirectKernel.grid_eq t.bits 1 L (d+1) f a) ⟨e, Nat.lt_succ_of_le he⟩ ⟨0,by decide⟩ hl
    refine Eq.trans ?_ big.symm
    simp only [_root_.Uniform2754.DirectKernel.grid,_root_.Uniform2754.DirectKernel.forwardRows,_root_.Uniform2754.DirectKernel.ascending,Nat.mul_one,Nat.mul_zero,Nat.shiftLeft_zero,
      zero_add,add_zero] at small
    rw [_root_.Uniform2754.DirectKernel.directSlot _ _ _ _ _ hl (Nat.lt_succ_of_le he)] at small
    rw [(atGroup ok (matchOK d hd) hg).1]
    exact small
  rfl

theorem single_assemble {B : Bank} {t : Table} {k top : ℕ} {V : Page} {A : Deck} {i : Bool}
    (addr : ℕ → ℕ → ℕ) (pick : ℕ → ℕ) (ok : B.Correct V)
    (matchOK : ∀ d ≤ top, B.Matches t k d (addr d)) (checked : t.Checked A k top i V)
    (bits D T : ℕ) :
    _root_.Uniform2754.DirectKernel.assemble bits top D T (B.single t k addr pick) =
    _root_.Uniform2754.DirectKernel.assemble bits top D T (t.splits k V pick) := by
  rw [_root_.Uniform2754.DirectKernel.assemble,_root_.Uniform2754.DirectKernel.assemble,_root_.Uniform2754.DirectKernel.descending_eq,_root_.Uniform2754.DirectKernel.descending_eq]
  refine sum_congr rfl fun d hd => ?_
  rw [single_eq addr pick ok matchOK checked d (Nat.le_of_lt_succ (mem_range.mp hd))]

def totalProduct (B : Bank) (t : Table) (addr : ℕ → ℕ → ℕ) (p : BatchPlan) (u b k G : ℕ) :=
  let m := p.top+1
  let D := den u b
  let C := _root_.Uniform2754.DirectKernel.assemble p.bits p.top D (16*radix b) (B.single t k addr p.pick)
  C * _root_.Uniform2754.DirectKernel.packCodes p.bits m (D/2048) (num u b) G p.codes

def rawCost (B : Bank) (t : Table) (addr : ℕ → ℕ → ℕ) (p : BatchPlan) (u b n k G j : ℕ) :=
  let m := p.top+1
  (den u b)^(n-p.top) * (16*radix b)^(n-k-p.top) *
    _root_.Uniform2754.DirectKernel.slice p.bits ((j+1)*(m*m)-1) (B.totalProduct t addr p u b k G)

theorem rawCost_eq (B : Bank) (t : Table) (addr : ℕ → ℕ → ℕ) (p : BatchPlan)
    (u b n k G j : ℕ) (hj : j < G)
    {V : Page} {A : Deck} {i : Bool} (ok : B.Correct V)
    (matchOK : ∀ d ≤ p.top, B.Matches t k d (addr d))
    (checked : t.Checked A k p.top i V) :
    B.rawCost t addr p u b n k G j = branchValue p.bits p.top u b n k j
      (t.totals V p.pick p.bits p.top u b k G p.codes) := by
  simp only [rawCost,totalProduct,branchValue,Table.totals,single_assemble addr p.pick ok matchOK checked]
  rw [_root_.Uniform2754.DirectKernel.directSlot _ _ _ _ _ (by positivity) hj]

#print axioms rawCost_eq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Bank
