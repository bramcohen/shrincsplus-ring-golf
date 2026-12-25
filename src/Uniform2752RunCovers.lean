import RefreshFrame2752
import Uniform2752AskedFootprint

/-! Section 3.2. The address obligation on the run that actually happens. `Covers` asks it of
the whole static footprint of the selected visit, which contains every stage. A failed visit only
read the queries on its own run, so a repaint may leave the rest of the footprint alone. Here the
obligation is on the calls of the run under the hash `h` of the table itself. -/

namespace Uniform2752.Refresh
open ShrincsGolf OracleComp RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry
open Uniform2754.Calls.Digest (Stage)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
open Uniform2752.Loop
open scoped Classical
noncomputable section
set_option autoImplicit false
attribute [local irreducible] message seed index stream msg footprint

variable {D : Finset Query} {s : MachineState} {m : Message} {N n : ℕ} [NeZero N]
    {Pl Out : Type} {J : Job Pl Out} {fs : History Pl}
    {x y : Env D N} {locked : Set D} {h t : Hash}

/-- As `Covers`, for the calls of the selected visit under `h` instead of its footprint. -/
structure RunCovers (J : Job Pl Out) (s : MachineState) (n : ℕ) (fs : History Pl)
    (x : Env D N) (allowed : Set D) (h : Hash) : Prop where
  seed_ok : Kept allowed (seed s)
  reads : ∀ p, J.select fs (x.2 (pos N n)) = some p → ∀ q,
    q ∈ Uniform2752.Asked.calls h (J.visit (nonce (baseOf s (extend D ∅ x.1)) N n)
      (x.2 (pos N n)) p) →
    (q ∈ Set.range (message s) → ∃ i : Fin N, i.val < N - n ∧ q = index s (extend D ∅ x.1) i.val) ∧
    (q ∉ Set.range (message s) → Kept allowed q)

/-- The footprint obligation implies the run obligation at every hash. -/
theorem Covers.run (ok : Covers J s n fs x locked) (h : Hash) : RunCovers J s n fs x locked h :=
  ⟨ok.seed_ok, fun p pick q hq =>
    ok.reads p pick q (Uniform2752.Asked.calls_subset_footprint h _ q hq)⟩

#print axioms Covers.run
end
end Uniform2752.Refresh
