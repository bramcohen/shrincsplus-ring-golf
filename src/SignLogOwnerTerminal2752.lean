import SignLogOwnerCycles2752
import SignOwnerReturned

/-! Instantiate the selected segment for termination from either a
typed return or the selected callback data. See SignLogOwnerCycles2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Opening
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.Signer.Scan
open OwnerPath (Height height)
open Stores.OwnerOffer.Callback (Done)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

variable {im : Image} {s t : MachineState} {h : Hash} {post : MachineState → Prop}
  {l : Height} {r k : ℕ} {p : Lower.Pairs} {a : BitVec 256}

theorem reject_post (reject : ∀ u : MachineState, u.pc = 0x136c →
    FixedSegment im h (fun _ => False) u 0 3) (u : MachineState) (pc : u.pc = 0x136c) :
    FixedSegment im h post u 0 3 :=
  (reject u pc).bind (b' := 0) (o' := 0) fun _ nope => False.elim nope

theorem Typed.terminal (ok : Typed s) (shared : Layout im) (code : TailCode im)
    (reject : ∀ u : MachineState, u.pc = 0x136c → FixedSegment im h (fun _ => False) u 0 3) :
    FixedSegment im h post s 0 84945 := by
  obtain ⟨_,_,_,_,_,_,back,count,ready,_⟩ := ok
  exact selected_segment shared code (reject_post reject) back count ready

theorem selected_terminal (shared : Layout im) (code : TailCode im)
    (reject : ∀ u : MachineState, u.pc = 0x136c → FixedSegment im h (fun _ => False) u 0 3)
    (done : Done (OwnerFinish.tree l) s t a) (hit : t.getReg .x10 = 1)
    (route : OwnerFinish.Route l r k p s) (count : k + height l = 36)
    (records : OwnerFinish.Records (OwnerCodec.tip r p s)) :
    FixedSegment im h post t 0 84945 := by
  obtain ⟨draw,good⟩ := done.selected_iff.mp hit
  exact selected_segment shared code (reject_post reject)
    (OwnerFinish.returned done draw good route) count
    (OwnerFinish.ready done (OwnerFinish.selected done draw good).2 records)

#print axioms reject_post
#print axioms Typed.terminal
#print axioms selected_terminal
end Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Opening
