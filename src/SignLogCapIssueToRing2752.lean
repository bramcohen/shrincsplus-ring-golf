import SignLogCapIssueLaunch2752
import SignLogCapIssueLayerOk2752

/-! From the paying state to the owner ring on the given cut-free trace to a successful
halt (route C). The paid launch reaches the HT2 request (`launch_arrive`). Each HT layer
then reports tag one and hands off to the next (`layer_ok`), with the count tables carried
across each handoff (`handoff_counts`). The search runs of the three layers are a
named premise. -/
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

/-- A handoff leaves the count tables alone. -/
theorem handoff_counts {l : Layer} {r k : ℕ} {ps : Lower.Pairs} {s t : MachineState}
    (out : Handoff l r k ps s t) (tab : allCounts (Bitmap.mem s)) : allCounts (Bitmap.mem t) := by
  refine allCounts.preserve tab fun x hx => ?_
  have b := hx.bounds
  refine out.frame x ⟨⟨.inl (by omega),fun mem => ?_⟩,?_,.inl ?_⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl <;>
      cases l <;> (try simp only [Attached.lower,Lower.carrySlot,Lower.nonceSlot,Lower.byLayer] at b) <;>
      revert b <;> decide
  · rintro rfl; revert b; decide
  · cases l <;> simp only [Attached.markBase] <;> omega

theorem to_ring (x : ShrincsGolf.Input SignerLog.sub.sizes .sign)
    (init : z = initialState SignerLog.sub .sign x)
    (a : LogCap.ScanAt z tree h mark fs i j old)
    (sel : Uniform2752.GiveUp.Phys.selectPhys mark fs (h (SaltWire.index z h i)) = some p)
    (pay : Paying old u i (h (SaltWire.index z h i)) p)
    (w : LogCap.Windows SignerLog.image)
    (run : Arrived u h T) (halt : Issued.Halt SignerLog.History.im T)
    (no : ¬ Reaches u h (LogCap.Cut (LogCap.Ready z tree h mark) (i+1) (j+1)))
    (search : ∀ d l s, Request LogCap.extra old d p (2^25-(i+1)) (26-(j+1)) l s →
      SearchAfter h p l s) :
    ∃ d R, AttachedEntry z h old d (2^25-(i+1)) (26-(j+1)) (h (SaltWire.index z h i)) p ∧
      Arrived u h R ∧ Arrived R h T ∧
      Ring LogCap.extra old d p (2^25-(i+1)) (26-(j+1)) R ∧ allCounts (Bitmap.mem R) ∧
      SameSalt d R := by
  obtain ⟨d,w2,att,a2,r2,req2,tab2,salt⟩ := launch_arrive x init a sel pay run halt
  obtain ⟨_,v2,_,_,_,c2,hand2,req1,b2,r2',s2⟩ :=
    layer_ok a w a2 r2 halt no req2 tab2 (search _ _ _ req2)
  obtain ⟨_,v1,_,_,_,c1,hand1,req0,b1,r1,s1⟩ :=
    layer_ok a w b2 r2' halt no req1 (handoff_counts hand2 c2) (search _ _ _ req1)
  obtain ⟨_,v0,_,_,_,c0,hand0,ring,b0,r0,s0⟩ :=
    layer_ok a w b1 r1 halt no req0 (handoff_counts hand1 c1) (search _ _ _ req0)
  exact ⟨d,v0,att,b0,r0,ring,handoff_counts hand0 c0,salt.trans (s2.trans (s1.trans s0))⟩

#print axioms handoff_counts
#print axioms to_ring
end Alias29.U2752.SignerLog.CapIssue
