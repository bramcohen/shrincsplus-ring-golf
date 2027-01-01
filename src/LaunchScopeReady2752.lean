import Uniform2752NonceScope

/-!
# Entry 37 (`1.1.1.13.4.10`): `LaunchScope`

Transports `ILaunch` across two oracles agreeing on `D ⊇ rawScope w.sk w.tree`
(`TrialScope2752.md`).
-/

set_option autoImplicit false

open ShrincsGolf OracleComp
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2752.Reader.PM
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.CappedWriter (Trial programs)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Channel
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Channel.Live
open scoped Classical

section
variable {K : Type} (w : Trial K) {D : Finset Query} {H : Hash}

theorem Ready2752.LaunchScope.checked
    (agree : ∀ q ∈ D, H q = w.h q)
    (sub : rawScope w.sk w.tree ⊆ D) :
    ILaunch programs w.sk H w.p w.tree w.x w.N w.E w.Active w.Fits ↔
    ILaunch programs w.sk w.h w.p w.tree w.x w.N w.E w.Active w.Fits := by
  unfold ILaunch
  constructor
  · rintro ⟨i, hi, eq, rest⟩
    exact ⟨i, hi, (scopeWalk w agree sub i).1.symm.trans eq, rest⟩
  · rintro ⟨i, hi, eq, rest⟩
    exact ⟨i, hi, (scopeWalk w agree sub i).1.trans eq, rest⟩

end

#print axioms Ready2752.LaunchScope.checked
