import Uniform2754ChainLateProofSatGridBound

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
open Finset
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000

/-- A group table for fixed block, flag and initial count. -/
structure Table where
  bits : ℕ
  count : ℕ → ℕ
  seeds : ℕ → ℕ → Seed
  rates : ℕ → ℕ → ℕ → ℕ

namespace Table
def word (t : Table) (k : ℕ) (V : Page) (d : ℕ) :=
  _root_.Uniform2754.DirectKernel.grid t.bits (t.count d) (4*(k+d+1)) (d+1) (successors k d V (t.seeds d)) (t.rates d)

def splits (t : Table) (k : ℕ) (V : Page) (pick : ℕ → ℕ) :=
  _root_.Uniform2754.DirectKernel.fetch t.bits k t.count pick (t.word k V)

structure Checked (t : Table) (A : Deck) (k top : ℕ) (i : Bool) (V : Page) : Prop where
  ratesOK : ∀ d ≤ top, ∀ e ≤ d, ∀ q < 4*(k+d+1),
    lane (k+d+1) (atCell A 28 k e (d-e) i) q = t.rates d e q
  bound : ∀ d ≤ top, ∀ g < t.count d, ∀ q < 4*(k+d+1),
    successors k d V (t.seeds d) g q ≤ 2^288
  space : ∀ d ≤ top,
    2^288 * (∑ e : Fin (d+1), ∑ q : Fin (4*(k+d+1)), t.rates d e.val q.val) < 2^t.bits

def Ready (t : Table) (n b age : ℕ) (w : Window) (V : Page) (pick : ℕ → ℕ)
    (top early late : ℕ) :=
  ∀ d ≤ top, pick d < t.count d ∧ seed n b age w (w.k+d) = t.seeds d (pick d) ∧
    ∀ e ≤ d, e ≤ early → d-e ≤ late →
      _root_.Uniform2754.DirectKernel.required (4*(w.k+d+1)) (t.rates d e) &&&
        _root_.Uniform2754.DirectKernel.missing (4*(w.k+d+1)) (successors w.k d V (t.seeds d) (pick d)) = 0

theorem splitLE {t : Table} {n b age top early late : ℕ} {i : Bool} {w : Window}
    {V Q : Page} {A : Deck} {pick : ℕ → ℕ}
    (ok : t.Checked A w.k top i V)
    (h : Covers (unitSize n) Q V) (link : t.Ready n b age w V pick top early late)
    (d : ℕ) (hd : d ≤ top) (e : ℕ) (he : e ≤ d) (lo : e ≤ early) (hi : d-e ≤ late) :
    applyPacked A 0 28 w.k (e+(d-e)) i (next n b Q age w (w.k+(e+(d-e)))) e ≤
      t.splits w.k V pick d e * unitSize n := by
  obtain ⟨hg,key,mask⟩ := link d hd
  rw [Nat.add_sub_of_le he,splits,_root_.Uniform2754.DirectKernel.fetch,if_pos ⟨he,hg⟩]
  exact gridBound A w.k d i t.bits (unitSize n) (t.count d) (t.seeds d) (t.rates d)
    h (ok.ratesOK d hd) (ok.bound d hd) (ok.space d hd) e (pick d) he hg key (mask e he lo hi)

#print axioms splitLE
end Table
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
