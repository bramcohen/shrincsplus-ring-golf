import Uniform2754ChainLateProofSatTable

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
open Finset Contacts Paths Batch
noncomputable section
set_option maxHeartbeats 1800000

/-- Shared over all input flags and decompositions of the same total. -/
structure Bank where
  bits : ℕ
  size : ℕ
  total : ℕ → ℕ
  seeds : ℕ → Seed
  words : ℕ → ℕ
  holes : ℕ → ℕ

namespace Bank
def values (B : Bank) (V : Page) (r : ℕ) :=
  entry (B.total r+1) ((B.seeds r).gain (B.total r) V)

def Correct (B : Bank) (V : Page) :=
  ∀ r < B.size, let L := 4*(B.total r+1)
    B.words r = _root_.Uniform2754.DirectKernel.ascending B.bits (B.values V r) L ∧
    B.holes r = _root_.Uniform2754.DirectKernel.missing L (B.values V r)

def Matches (B : Bank) (t : Table) (k d : ℕ) (ix : ℕ → ℕ) :=
  B.bits = t.bits ∧ ∀ g < t.count d,
    ix g < B.size ∧ B.total (ix g) = k+d ∧ B.seeds (ix g) = t.seeds d g

def read (B : Bank) (t : Table) (k d : ℕ) (ix : ℕ → ℕ) :=
  let L := 4*(k+d+1)
  _root_.Uniform2754.DirectKernel.grab t.bits L ((d+1)*t.count d)
    (_root_.Uniform2754.DirectKernel.ascending (t.bits*L) (fun g => B.words (ix g)) (t.count d) *
      _root_.Uniform2754.DirectKernel.reverseRows t.bits (t.count d) L (d+1) (t.rates d))

variable {B : Bank} {t : Table} {k d : ℕ} {ix : ℕ → ℕ} {V : Page}

theorem atGroup (ok : B.Correct V) (h : B.Matches t k d ix) {g : ℕ} (hg : g < t.count d) :
    B.words (ix g) = _root_.Uniform2754.DirectKernel.ascending t.bits (successors k d V (t.seeds d) g) (4*(k+d+1)) ∧
    B.holes (ix g) = _root_.Uniform2754.DirectKernel.missing (4*(k+d+1)) (successors k d V (t.seeds d) g) := by
  obtain ⟨hr,hj,hs⟩ := h.2 g hg
  simpa only [values,successors,hj,hs,h.1] using ok (ix g) hr

theorem read_eq (ok : B.Correct V) (h : B.Matches t k d ix) :
    B.read t k d ix = t.word k V d := by
  unfold read Table.word _root_.Uniform2754.DirectKernel.grid _root_.Uniform2754.DirectKernel.forwardRows
  simp only [_root_.Uniform2754.DirectKernel.ascending_eq]
  congr 2
  exact sum_congr rfl fun g hg => congrArg (· * _) ((atGroup ok h (mem_range.mp hg)).1.trans (_root_.Uniform2754.DirectKernel.ascending_eq _ _ _))

def Ready (B : Bank) (t : Table) (n b age : ℕ) (w : Window)
    (addr : ℕ → ℕ → ℕ) (pick : ℕ → ℕ) (top early late : ℕ) :=
  ∀ d ≤ top, pick d < t.count d ∧ seed n b age w (w.k+d) = t.seeds d (pick d) ∧
    ∀ e ≤ d, e ≤ early → d-e ≤ late →
      _root_.Uniform2754.DirectKernel.required (4*(w.k+d+1)) (t.rates d e) &&& B.holes (addr d (pick d)) = 0

theorem ready_of {n b age top early late : ℕ} {w : Window}
    {addr : ℕ → ℕ → ℕ} {pick : ℕ → ℕ}
    (ok : B.Correct V) (h : ∀ d ≤ top, B.Matches t w.k d (addr d))
    (r : B.Ready t n b age w addr pick top early late) :
    t.Ready n b age w V pick top early late := by
  intro d hd
  obtain ⟨hg,hs,mask⟩ := r d hd
  refine ⟨hg,hs,?_⟩
  rw [← (atGroup ok (h d hd) hg).2]
  exact mask

#print axioms read_eq
#print axioms ready_of
end Bank
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
