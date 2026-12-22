import Uniform2754ChainLateProofSatLow
import Uniform2754ChainLateProofSatKey
import Uniform2754ChainLateProofSatStep

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
open Finset Contacts Paths Batch
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000

/-- The rows in a batch share one choice of successor group for each degree. -/
structure BatchPlan where
  bits : ℕ
  top : ℕ
  codes : ℕ
  pick : ℕ → ℕ

def BatchPlan.cost (p : BatchPlan) (t : Table) (V : Page) (u b n k G j : ℕ) :=
  branchValue p.bits p.top u b n k j (t.totals V p.pick p.bits p.top u b k G p.codes)

def BatchPlan.Fits (p : BatchPlan) (t : Table) (V : Page) (u b n G j : ℕ) (r : RowKey) :=
  let L := rates u b n r.age r.w
  let early := _root_.Uniform2754.DirectKernel.quota L false
  let late := _root_.Uniform2754.DirectKernel.quota L true
  0 < p.bits ∧ r.w.k+p.top ≤ n ∧ p.top < min (n+1) (cut b n r.w.k) ∧
  L.length ≤ n ∧ r.w.k+r.w.x+r.w.y+r.w.z ≤ n ∧
  (r.w.ty = 0 ∨ r.w.ty = 2) ∧ (r.w.tz = 0 ∨ r.w.tz = 2) ∧
  weightKey n r.age r.w = _root_.Uniform2754.DirectKernel.slice 17 j p.codes ∧
  (cut b n r.w.k ≤ p.top+1 ∨ L.length ≤ p.top ∨ early+late ≤ p.top) ∧
  (∀ a < G, 2*((den u b * (16*radix b))^p.top * 2^t.bits) *
    _root_.Uniform2754.DirectKernel.profileMass (den u b / 2048) (num u b) (_root_.Uniform2754.DirectKernel.slice 17 a p.codes) < 2^p.bits) ∧
  t.Ready n b r.age r.w V p.pick p.top early late

theorem BatchPlan.bound {u b n G j : ℕ} {A : Deck} {V Q : Page} {p : BatchPlan}
    {t : Table} {r : RowKey} (hn : n ≤ 28) (ht : 0 < den u b * (16*radix b))
    (hj : j < G) (ok : t.Checked A r.w.k p.top r.i V) (h : Covers (unitSize n) Q V)
    (fit : p.Fits t V u b n G j r) :
    r.w.k ≤ n ∧ low u b n A Q r.i r.age r.w ≤ p.cost t V u b n r.w.k G j * unitSize n := by
  obtain ⟨bits,hk,lo,size,sz,hy,hz,code,lim,small,link⟩ := fit
  refine ⟨by omega, lowLE (v := p.codes) ⟨j,hj⟩ ok h bits ht hk lo small size ?_ lim link⟩
  exact (rates_key u b n r.age r.w hn sz hy hz).trans
    (congrArg (_root_.Uniform2754.DirectKernel.profile (den u b / 2048) (num u b)) code)

def Store.cost (S : Store) (plans : ℕ → BatchPlan) (tables : Bool → ℕ → Table)
    (V : Page) (u b n g j : ℕ) :=
  let r := S.key g j
  (plans g).cost (tables r.i r.w.k) V u b n r.w.k (S.count g) j

theorem Store.batchOK {u b n : ℕ} {S : Store} {I Q V : Page} {A : Deck}
    {tail : Tail} {plans : ℕ → BatchPlan} {tables : Bool → ℕ → Table}
    (hb : b < 10) (hn : n ≤ 28) (hd : 0 < Packed.scale u b n 1)
    (ht : 0 < den u b * (16*radix b)) (h : Covers (unitSize n) Q V)
    (checked : ∀ g < S.groups, ∀ j < S.count g,
      let r := S.key g j
      (tables r.i r.w.k).Checked A r.w.k (plans g).top r.i V)
    (fit : ∀ g < S.groups, ∀ j < S.count g,
      let r := S.key g j
      (plans g).Fits (tables r.i r.w.k) V u b n (S.count g) j r)
    (suffix : ∀ i k, k ≤ n → ∀ c, (c = 0 ∧ S.pool i k ≠ 0) ∨ c = cut b n k →
      high u b n A Q i k c ≤ tail i k c * unitSize n)
    (test : S.Tests u b n I tail (S.cost plans tables V u b n)) :
    S.Bounded n (advance u b n A I Q) := by
  refine Store.stepOK hb hd ?_ suffix test
  intro g hg j hj
  exact BatchPlan.bound hn ht hj (checked g hg j hj) h (fit g hg j hj)

#print axioms Store.batchOK
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
