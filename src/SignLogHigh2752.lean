import SignLogToHT22752
import SignSavedPath
import SignMenuDigits2752

/-! See docs/reduction/SignLogHigh2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark)
set_option autoImplicit false

def SeedWords (entry t : MachineState) : Prop :=
  ∀ x : Word, x = 16 ∨ x = 24 → t.getMem x = entry.getMem x

def scanMemoryPlus (entry : MachineState) (h : Hash) (tree : MachineState) : Invariant :=
  withMemory entry h fun m => SavedPath.projection tree m ∧
    (∀ x : {a : Word // Outside a}, 0xff6000 ≤ x.val.toNat → m x = entry.getMem x.val) ∧
    (∀ x : {a : Word // Outside a}, x.val = 16 ∨ x.val = 24 → m x = entry.getMem x.val)

variable {entry tree s : MachineState} {h : Hash} {mark : Mark} {n k : ℕ} {st : St}

theorem loaded_high (live : Live' entry h mark (scanMemoryPlus entry h tree) n k st s) :
    Stores.Menu.High entry s :=
  fun x hi => live.1.tables.2.2.1 ⟨x,Retained.outside (.inr hi)⟩ hi

theorem add_high (live : Live' entry h mark (withMemory entry h (SavedPath.projection tree))
    n k st s) (high : Stores.Menu.High entry s) (low : SeedWords entry s) :
    Live' entry h mark (scanMemoryPlus entry h tree) n k st s :=
  ⟨⟨live.1.fuel,live.1.slot,live.1.paid,live.1.length,live.1.tape,live.1.ready,live.1.target,
    live.1.tables.1,live.1.tables.2,(fun x hi => high x.val hi),fun x hx => low x.val hx⟩,live.2⟩

end Alias29.U2752.SignerLog.Scan.TargetStages
