import SignLogExitLink2752
import SignLogCapRestore2752
import SignLogCapInstalled2752
import SignFirstScan
import SignLogPaid2752

/-! See docs/reduction/SignLogIndexedCover2752.md. -/
namespace Alias29.U2752.LogCap
open SignerLog.Scan (ExitLink)
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.Contest
open Signer.Scan (FirstResume restored)
open SignerLog.Scan (Both logInv_nil)
open Uniform2752.Digest (Mark)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000
attribute [local irreducible] SaltWire.index SaltWire.hide

theorem first_exact {entry tree s : MachineState} {h : Hash} {mark : Mark}
    (d : FirstResume entry h mark s) (zero : s.getMem SignerLog.Log.LOG = 0)
    (counts : Signer.Scan.allCounts (Signer.Scan.Bitmap.mem s))
    (path : Signer.Scan.SavedPath.Data tree s)
    (high : ∀ x : Word, 0xff6000 ≤ x.toNat → s.getMem x = entry.getMem x)
    (seed : ∀ x : Word, x = 16 ∨ x = 24 → s.getMem x = entry.getMem x)
    (stored : StoredRoot tree s mark) (pads : PadZero s) :
    ∃ t, ExitLink SignerLog.image h s t 33 ∧ ScanAt entry tree h mark [] 0 0 t := by
  have paid : (s.getMem 0x18d8).toNat = 0 := by rw [d.paid]; rfl
  have run := resume_steps installed d.pc d.state (i := 0) (j := 0)
    (by decide) (by decide) d.index paid
  have data : Carry entry tree h mark s := ⟨d.saved,d.table,d.tokens,path,high,seed,counts,stored,pads⟩
  have both : Both [] s := ⟨d.bitmap,logInv_nil zero⟩
  let u := (restored (resumed s)).setPC (guardPC 0 0)
  have keep (x : Word) (hx : x.toNat < 4096 ∨ 4160 ≤ x.toNat) :
      u.getMem x = s.getMem x := Signer.Scan.resumed_mem s 0 x hx
  have b : Carry entry tree h mark u :=
    data.transfer fun x hx => keep x (by have := hx.away; omega)
  have bound : u.getReg .x26 = limit 0 :=
    returned_limit (s := called s) d.state paid (by decide)
  have active : Active 0 0 := by decide
  have init : ScanAt entry tree h mark [] 0 0 u := by
    refine ⟨active,le_rfl,rfl,?_,?_,?_,?_,bound,?_,rfl,?_,
      ⟨d.state,rfl,rfl,rfl,rfl,rfl,rfl,rfl,b.table,b.tokens⟩,b⟩
    · have msg := d.saved.message
      exact ⟨rfl,msg 48 (by decide),msg 56 (by decide),msg 64 (by decide),msg 72 (by decide),rfl⟩
    · change s.getMem (s.getReg .x2 + 16) = _
      rw [d.state]
      exact d.saved.lo
    · change s.getMem (s.getReg .x2 + 24) = _
      rw [d.state]
      exact d.saved.hi
    · change s.getMem (s.getReg .x2) = _
      rw [d.state]
      exact d.index
    · rw [keep _ (by decide)]
      exact paid
    · exact both.frame fun x hx => keep x (.inr (by have := history_band hx; omega))
  exact ⟨u,ExitLink.steps run,init⟩

#print axioms first_exact
end Alias29.U2752.LogCap
