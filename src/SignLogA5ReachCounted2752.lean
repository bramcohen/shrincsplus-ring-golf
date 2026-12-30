import SignLogCapIssueToRing2752
import SignLogCapCountedAssembly2752
import SignLogCapInstalled2752
import SignLogCapIssueRows2752

/-! The same three counted searches suffice on a cut-free successful path.
See A5Reach2752.md. -/
namespace Alias29.U2752.SignerLog.CapIssue
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.Contest
open Alias29.U2752.Signer.Scan
open Signer.Scan (Paying allCounts AttachedEntry)
open Attached (Layer Handoff)
open Attached.Route (Request Ring SameSalt)
open SignerLog.Scan.Offers (SearchAfter)
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

variable {z tree old u T : MachineState} {h : Hash} {mark : Mark}
    {fs : History Place} {i j : ℕ} {p : Place}

theorem countedRows (x : ShrincsGolf.Input SignerLog.sub.sizes .sign)
    (init : z = initialState SignerLog.sub .sign x)
    (search : ∀ i j l, LogCap.AfterBuilder z tree h mark i j l)
    (owner : ∀ i j, LogCap.OwnerWithDecode z tree h mark i j) :
    RowSupply z h (fun t a => t = tree ∧ a = mark) := by
  rintro t a ⟨rfl,rfl⟩ i j u pay
  exact LogCap.Pay.rows_with_decode x init pay (fun l => (search i j l).supply) (owner i j)

theorem countedRing (x : ShrincsGolf.Input SignerLog.sub.sizes .sign)
    (init : z = initialState SignerLog.sub .sign x)
    (a : LogCap.ScanAt z tree h mark fs i j old)
    (sel : Uniform2752.GiveUp.Phys.selectPhys mark fs (h (SaltWire.index z h i)) = some p)
    (pay : Paying old u i (h (SaltWire.index z h i)) p)
    (run : Arrived u h T) (halt : Issued.Halt SignerLog.History.im T)
    (no : ¬ Reaches u h (LogCap.Cut (LogCap.Ready z tree h mark) (i+1) (j+1)))
    (search : ∀ l, LogCap.AfterBuilder z tree h mark i j l) :
    ∃ d R, AttachedEntry z h old d (2^25-(i+1)) (26-(j+1)) (h (SaltWire.index z h i)) p ∧
      Arrived u h R ∧ Arrived R h T ∧
      Ring LogCap.extra old d p (2^25-(i+1)) (26-(j+1)) R ∧ allCounts (Bitmap.mem R) ∧
      SameSalt d R := by
  obtain ⟨d,w2,att,a2,r2,req2,tab2,salt⟩ := launch_arrive x init a sel pay run halt
  obtain ⟨_,v2,_,_,_,c2,hand2,req1,b2,r2',s2⟩ :=
    layer_ok a LogCap.installed a2 r2 halt no req2 tab2
      (search _ _ _ _ _ _ a sel req2 tab2)
  obtain ⟨_,v1,_,_,_,c1,hand1,req0,b1,r1,s1⟩ :=
    layer_ok a LogCap.installed b2 r2' halt no req1 (handoff_counts hand2 c2)
      (search _ _ _ _ _ _ a sel req1 (handoff_counts hand2 c2))
  obtain ⟨_,v0,_,_,_,c0,hand0,ring,b0,r0,s0⟩ :=
    layer_ok a LogCap.installed b1 r1 halt no req0 (handoff_counts hand1 c1)
      (search _ _ _ _ _ _ a sel req0 (handoff_counts hand1 c1))
  exact ⟨d,v0,att,b0,r0,ring,handoff_counts hand0 c0,salt.trans (s2.trans (s1.trans s0))⟩

#print axioms countedRows
#print axioms countedRing
end Alias29.U2752.SignerLog.CapIssue
