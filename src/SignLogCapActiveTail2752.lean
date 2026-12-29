import SignLogCapTail2752
import SignLogCapPhysical2752
import SignLogIndexedBoot2752
import SignLogTargetPaid2752

/-! See docs/reduction/SignLogCapActiveTail2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf ShrincsGolf.Riscv OracleComp OracleComp.EvalDist RiscvZkvm.Rv64
open Uniform2752 Uniform2752.GiveUp.Phys
open LogCapTail (ActiveCappedRows HasCappedRows CapStageModel CapActualCover)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 3000000

variable {sk : SecretKey} {m : Message} {μ : Digest.Mark} {D : Finset Query}
    {cover : Covers D}

def CapSearch.active (law : CapSearch sk m μ cover) :
    ActiveCappedRows sub visit S sk m μ D :=
  ⟨(cap_input sk m μ cover law).first⟩

def PhysicalRows.active (rows : PhysicalRows sk m μ cover) :
    ActiveCappedRows sub visit S sk m μ D := rows.search.active

theorem physical_capped_rows (rows : ∀ E : Finset Query, ∀ ok : Covers E,
    PhysicalRows sk m μ ok) : HasCappedRows sub visit S sk m μ :=
  LogCapTail.hasCappedRows_of_all fun E ok => (rows E ok).active

theorem physical_stages (sk : SecretKey) (m : Message) :
    CapStageModel sub visit S sk m :=
  ⟨loaded sk m,compose sk m,⟨stage3 sk m,stage2 sk m,stage1 sk m,stage0 sk m⟩,
    fun _ ok => logReplay sk m (initialState sub .sign (sk,m)) ok⟩

theorem physical_cover (paths : LogCap.BootPaths sk m) : CapActualCover sub visit sk m :=
  CapActualCover.ofStopped paths.stops

end
end Alias29.U2752.SignerLog.Scan.TargetStages
