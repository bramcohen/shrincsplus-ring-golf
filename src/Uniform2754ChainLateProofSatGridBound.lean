import Uniform2754ChainLateProofSatSeed
import Uniform2754ChainLateProofDpDirectSplit
import Uniform2754ChainLateProofDpDirectFlags
import Uniform2754ChainLateProofDpDirectRoom

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
open Finset
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

theorem seedBound {unit : ℕ} {Q V : Page} (h : Covers unit Q V)
    {n b age : ℕ} {w : Window} {j : ℕ} {t : Seed} (key : seed n b age w j = t)
    (q : ℕ) (nz : entry (j+1) (t.gain j V) q ≠ 0) :
    entry (j+1) (next n b Q age w j) q ≤ entry (j+1) (t.gain j V) q * unit := by
  rw [next_eq,key]
  exact h.gain t j _ _ _ nz

def successors (k d : ℕ) (V : Page) (seeds : ℕ → Seed) (g : ℕ) :=
  entry (k+d+1) ((seeds g).gain (k+d) V)

theorem gridBound {n b age : ℕ} {w : Window} {Q V : Page}
    (A : Deck) (k d : ℕ) (i : Bool) (bits unit G : ℕ)
    (seeds : ℕ → Seed) (a : ℕ → ℕ → ℕ)
    (h : Covers unit Q V)
    (rates : ∀ e ≤ d, ∀ q < 4*(k+d+1),
      lane (k+d+1) (atCell A 28 k e (d-e) i) q = a e q)
    {cap : ℕ} (hv : ∀ g < G, ∀ q < 4*(k+d+1), successors k d V seeds g q ≤ cap)
    (room : cap * (∑ e : Fin (d+1), ∑ q : Fin (4*(k+d+1)), a e.val q.val) < 2^bits)
    (e g : ℕ) (he : e ≤ d) (hg : g < G)
    (key : seed n b age w (k+d) = seeds g)
    (present : _root_.Uniform2754.DirectKernel.required (4*(k+d+1)) (a e) &&&
      _root_.Uniform2754.DirectKernel.missing (4*(k+d+1)) (successors k d V seeds g) = 0) :
    applyPacked A 0 28 k d i (next n b Q age w (k+d)) e ≤
      _root_.Uniform2754.DirectKernel.slice (bits*(4*(k+d+1))) (e*G+g)
        (_root_.Uniform2754.DirectKernel.grid bits G (4*(k+d+1)) (d+1) (successors k d V seeds) a) * unit := by
  refine splitGrid A k d i _ bits unit
    (fun g q => successors k d V seeds g.val q.val) (fun e q => a e.val q.val)
    (fun g q => hv g.val g.isLt q.val q.isLt) room
    (_root_.Uniform2754.DirectKernel.grid_eq bits G _ _ (successors k d V seeds) a)
    ⟨e,Nat.lt_succ_of_le he⟩ ⟨g,hg⟩ ?_ (fun q => rates e he _ q.isLt) ?_
  · intro o s _
    simp only [next, shift, show Badges.raise 2 = Badges.raise 1 by rfl]
  intro q ha
  exact seedBound h key q.val (_root_.Uniform2754.DirectKernel.usable present q.val q.isLt ha)

#print axioms gridBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
