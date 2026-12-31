import SignLogCapOwnerRetry2752
import SignLogCapOwnerClear2752
import SignLogMenuSeek2752

/-! See docs/reduction/LogCapOwnerStart2752.md. -/
namespace Alias29.U2752.LogCap.OwnerStart
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan
open Stores.Owner (Height)
open RingRows.LogCharge (SideWord SideFrame)
open SignerLog.Scan.TargetStages (SearchStart)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

variable {s t : MachineState} {d : Height} {x : Word}

theorem stable (a : SearchStart d s t) (side : SideFrame s t) (hx : StableWord x) :
    t.getMem x = s.getMem x := by
  rcases hx with (retry|path|seed|pack)|cell
  · exact a.ready.retry x retry
  · apply a.storage
    unfold SavedPath.region at path
    unfold RingRows.InputStorage RingRows.PathStorage RingRows.Storage
    omega
  · apply side
    rcases seed with rfl|rfl <;> unfold SideWord <;> decide
  · have := pack.bounds
    by_cases low : x.toNat < 5040
    · exact a.ready.fields x (by omega) (by omega)
    · apply a.storage
      unfold RingRows.InputStorage RingRows.PathStorage RingRows.Storage
      omega
  · have := cell.bounds
    exact a.storage x (.inl (.inl (.inl (by omega))))

theorem keep (a : SearchStart d s t) (side : SideFrame s t) :
    ∀ x, saved x → t.getMem x = s.getMem x := by
  rintro x (st|(first|second|⟨i,hi,rfl⟩)|rfl|rfl|rfl)
  · exact stable a side st
  · exact a.ready.history _ (.inl first)
  · exact a.ready.history _ (.inr second)
  · apply side
    unfold SideWord
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  · exact a.ready.saved _ (by decide) (by decide) (by decide)
  · exact a.ready.saved _ (by decide) (by decide) (by decide)
  · exact a.ready.fields _ (by decide) (by decide)

theorem tip_inputs (a : SearchStart d s t) :
    Stores.Menu.Table t ∧ (∀ j < 2, Signer.MenuMiss.degree t j ≤ 7) ∧
      ∀ o < d.count, Stores.Menu.Clear o t :=
  ⟨a.ready.parameters.table,a.ready.parameters.digits,a.ready.clear⟩

#print axioms stable
#print axioms keep
#print axioms tip_inputs
end Alias29.U2752.LogCap.OwnerStart
