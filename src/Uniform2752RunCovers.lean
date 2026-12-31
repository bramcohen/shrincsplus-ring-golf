import RefreshFrame2752
import Uniform2752AskedReads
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
structure RunCovers (J : Job Pl Out) (s : MachineState) (n : ℕ) (fs : History Pl)
  (x : Env D N) (allowed : Set D) (h : Hash) : Prop where
 seed_ok : Kept allowed (seed s)
 reads : ∀ p, J.select fs (x.2 (pos N n)) = some p → ∀ q,
  q ∈ Uniform2752.Asked.calls h (J.visit (nonce (baseOf s (extend D ∅ x.1)) N n)
    (x.2 (pos N n)) p) →
  (q ∈ Set.range (message s) → ∃ i : Fin N, i.val < N - n ∧ q = index s (extend D ∅ x.1) i.val) ∧
  (q ∉ Set.range (message s) → Kept allowed q)
end
end Uniform2752.Refresh
