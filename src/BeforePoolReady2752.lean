import Uniform2752NoncePoolReadout

/-!
# Entry 27 (`4.7.2.2`): `BeforePool`

Recovers the original pre-exchange table and private-coin permutation
`Ω ≃ Pool a D E` from `PoolReadout` and `Draw.free` (`BeforePool2752.md`).
-/

set_option autoImplicit false

open ShrincsGolf OracleComp
open Uniform2754.Compiler
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.CappedWriter (size)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open _root_.Alias29.U2754.Images (request install)
open scoped Classical

theorem Ready2752.BeforePool.checked
    {Ω V : Type} {n : ℕ} {D : Finset Query}
    {B : Draw Ω Empty V n D} {a : Adversary size}
    {sites : ∀ sk b, request (installationSeed sk) b ∈ D} {E : Type}
    (u : PoolReadout B a sites E) (i j : Half) (C : B.freeData i j) :
    ∃ p : Ω ≃ Pool a D E, ∀ w,
      B.before w i j =
        install (installationSeed (key i j)) D (sites (key i j))
          (p w).1.1 (p w).2.1 ∧
      B.coins w = privateTape a D E (p w) := by
  obtain ⟨ρ, hρ⟩ := B.free i j C
  refine ⟨ρ.symm.trans (u.pool i j), fun w => ?_⟩
  have hv := hρ (ρ.symm w)
  rw [Equiv.apply_symm_apply] at hv
  exact ⟨hv.1.trans (u.last (ρ.symm w) i j), hv.2.trans (u.coins (ρ.symm w) i j)⟩

#print axioms Ready2752.BeforePool.checked
