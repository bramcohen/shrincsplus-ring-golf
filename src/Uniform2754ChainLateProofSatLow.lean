import Uniform2754ChainLateProofSatTable
import Uniform2754ChainLateProofDpDirectQuota
import Uniform2754ChainLateProofSatProfileUpper

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
open Finset Contacts Paths Batch
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000

def Table.totals (t : Table) (V : Page) (pick : ℕ → ℕ)
    (bits top u b k G v : ℕ) :=
  let m := top+1
  let D := den u b
  let C := _root_.Uniform2754.DirectKernel.assemble bits top D (16*radix b) (t.splits k V pick)
  _root_.Uniform2754.DirectKernel.grab bits (m*m) G (C * _root_.Uniform2754.DirectKernel.packCodes bits m (D/2048) (num u b) G v)

def branchValue (bits top u b n k g z : ℕ) :=
  (den u b)^(n-top) * (16*radix b)^(n-k-top) * _root_.Uniform2754.DirectKernel.slice (bits*((top+1)*(top+1))) g z

theorem lowLE {n b age top bits u G v : ℕ} {i : Bool} {w : Window}
    {V Q : Page} {A : Deck} {pick : ℕ → ℕ} {t : Table}
    (g : Fin G)
    (ok : t.Checked A w.k top i V) (h : Covers (unitSize n) Q V)
    (hb : 0 < bits) (ht : 0 < den u b * (16*radix b))
    (hk : w.k+top ≤ n) (lo : top < min (n+1) (cut b n w.k))
    (small : ∀ j < G, 2*((den u b * (16*radix b))^top * 2^t.bits) *
      _root_.Uniform2754.DirectKernel.profileMass (den u b / 2048) (num u b) (_root_.Uniform2754.DirectKernel.slice 17 j v) < 2^bits)
    (size : (rates u b n age w).length ≤ n)
    (key : rates u b n age w = _root_.Uniform2754.DirectKernel.profile (den u b / 2048) (num u b) (_root_.Uniform2754.DirectKernel.slice 17 g.val v))
    (limit : cut b n w.k ≤ top+1 ∨ (rates u b n age w).length ≤ top ∨
      _root_.Uniform2754.DirectKernel.quota (rates u b n age w) false + _root_.Uniform2754.DirectKernel.quota (rates u b n age w) true ≤ top)
    (link : t.Ready n b age w V pick top
      (_root_.Uniform2754.DirectKernel.quota (rates u b n age w) false) (_root_.Uniform2754.DirectKernel.quota (rates u b n age w) true)) :
    low u b n A Q i age w ≤ branchValue bits top u b n w.k g.val
      (t.totals V pick bits top u b w.k G v) * unitSize n := by
  let L := rates u b n age w
  have base : countPoint L.get 1 1 < Packed.base L := by
    rw [show countPoint L.get 1 1 = Packed.value L 1 1 from Packed.point L 1 1, Packed.base]
    exact Nat.lt_succ_self _
  unfold low branchValue
  refine compactProfileUpper bits top u b n w.k (cut b n w.k) (unitSize n)
    L (t.splits w.k V pick) _ v g hb size hk lo
    (fun d _ e _ => _root_.Uniform2754.DirectKernel.fetchCap t.bits top (den u b) (16*radix b) w.k t.count pick
       (fun j => successors w.k j V (t.seeds j)) t.rates ht d e)
    small (_root_.Uniform2754.DirectKernel.skipBeyond L size base limit) ?_ key ?_
  · intro d hd e he nz
    obtain ⟨_,early,late⟩ := _root_.Uniform2754.DirectKernel.weightRegion L size base (by omega : d ≤ n) he nz
    exact Table.splitLE ok h link d hd e he early late
  rw [Table.totals,Table.splits,_root_.Uniform2754.DirectKernel.assemble_fetch]

#print axioms lowLE
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
