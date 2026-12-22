import Uniform2754LightSmallRows
import Uniform2754LightTraceQ8All
import Uniform2754LightTraceQ9All
import Uniform2754LightTraceQ10All
import Uniform2754LightTraceQ11All
import Uniform2754LightTraceQ12All
import Uniform2754LightTraceQ13All
import Uniform2754LightTraceQ14All
import Uniform2754LightTraceQ15All
import Uniform2754LightTraceQ16All
import Uniform2754LightTraceQ17All
import Uniform2754LightTraceQ18All
import Uniform2754LightTraceQ19All

/-! UNTESTED. Select the existing stream by load. Each concrete index reduces to its saved rows without deciding a proposition over the stream. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid)
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 32000
namespace BankLoad


open _root_.Uniform2754.LightNumericBill (TraceRows)

def savedRows : (t : Fin 28) → 7 ≤ t.val → t.val ≤ 18 →
    (i : Fin 3) → TraceRows (traceSetup t (settingsAt t) i)
  | ⟨0, _⟩, h, _ => False.elim ((by decide : ¬7 ≤ (0 : ℕ)) h)
  | ⟨1, _⟩, h, _ => False.elim ((by decide : ¬7 ≤ (1 : ℕ)) h)
  | ⟨2, _⟩, h, _ => False.elim ((by decide : ¬7 ≤ (2 : ℕ)) h)
  | ⟨3, _⟩, h, _ => False.elim ((by decide : ¬7 ≤ (3 : ℕ)) h)
  | ⟨4, _⟩, h, _ => False.elim ((by decide : ¬7 ≤ (4 : ℕ)) h)
  | ⟨5, _⟩, h, _ => False.elim ((by decide : ¬7 ≤ (5 : ℕ)) h)
  | ⟨6, _⟩, h, _ => False.elim ((by decide : ¬7 ≤ (6 : ℕ)) h)
  | ⟨7, _⟩, _, _ => rowsQ8
  | ⟨8, _⟩, _, _ => rowsQ9
  | ⟨9, _⟩, _, _ => rowsQ10
  | ⟨10, _⟩, _, _ => rowsQ11
  | ⟨11, _⟩, _, _ => rowsQ12
  | ⟨12, _⟩, _, _ => rowsQ13
  | ⟨13, _⟩, _, _ => rowsQ14
  | ⟨14, _⟩, _, _ => rowsQ15
  | ⟨15, _⟩, _, _ => rowsQ16
  | ⟨16, _⟩, _, _ => rowsQ17
  | ⟨17, _⟩, _, _ => rowsQ18
  | ⟨18, _⟩, _, _ => rowsQ19
  | ⟨n+19, _⟩, _, h => by change n+19 ≤ 18 at h; omega

def publicRows (t : Fin 28) (lo : 2 ≤ t.val) (hi : t.val ≤ 18) (i : Fin 3) :
    TraceRows (traceSetup t (settingsAt t) i) :=
  if h : t.val ≤ 6 then smallRows t lo h i else savedRows t (by omega) hi i

#print axioms publicRows
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
