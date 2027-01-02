import ReaderLinkMarginal2752
import Uniform2752NoncePoolIndex

/-! ReaderLinkPool2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout
open ShrincsGolf Finset
open Uniform2754.Menu (Answer)
open Short2755.Windows (floorQ)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 10000
set_option maxRecDepth 16000

variable {N : ℕ}

open OracleComp Uniform2754.Compiler
open Uniform2754.Menu.Transport.QueueSite Uniform2754.Menu.Transport.QueueSite.Layout
open CappedWriter (size)
open Channel Channel.Live
open _root_.Alias29.U2754.Images (request)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open _root_.Uniform2752.Reader.PM (Tab)
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000

variable {Ω V E G : Type} [Fintype Ω] [Fintype E] [Fintype G]
    {D : Finset Query} {B : Draw Ω Empty V N D}
    {a : Adversary size} {sites : ∀ sk b, request (installationSeed sk) b ∈ D}
    (u : PoolReadout B a sites E)
    (H : Profile (PoolReadout.Basis a E) G D N)

theorem pool_bound (L : Ω → Half → Half → Prop) (cap : N ≤ 2^127)
    (hit : ∀ w i j, L w i j →
      H.event (u.index (w,i,j)).1 (B.lastTable w i j) = 1) :
    (∑ w, ∑ i, ∑ j, ind (L w i j)) ≤
      ((Fintype.card Ω : ℚ) * (2^128 * 2^128)) * (6 * (N : ℚ) * floorQ^2) := by
  have h := Profile.bound (C := fun _ : PoolReadout.Basis a E => Tab D)
    (R := fun _ _ => Unit) PoolReadout.split PoolReadout.identity PoolReadout.shuffle
    PoolReadout.seed (PoolReadout.cover sites) PoolReadout.raw u.index H cap
  have card : (Fintype.card Half : ℚ) = 2^128 := by rw [Fintype.card_fin]; norm_cast
  rw [funext u.destinationAt] at h
  simp only [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, card] at h
  refine le_trans ?_ h
  refine sum_le_sum fun w _ => sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  change ind (L w i j) ≤ H.event (u.index (w,i,j)).1 (B.lastTable w i j)
  by_cases hL : L w i j
  · rw [hit w i j hL]
    simp [ind,hL]
  · rw [show ind (L w i j) = 0 by simp [ind,hL]]
    unfold Profile.event Profile.atRecord Profile.cost ind
    split <;> norm_num

#print axioms pool_bound
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LinkReadout
