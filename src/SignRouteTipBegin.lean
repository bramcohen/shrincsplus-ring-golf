import SignRouteTipFirst

/-! Reduce the lower search obligation to the post-reduction state
of the very first tip, or to a later resumed search. -/
namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Wire (mkQuery)
open LowerFrames (tipPC choose w seekPC First)
open Issued (QueryAt)
open RingRows (Run)
set_option autoImplicit false
set_option maxRecDepth 17000
set_option maxHeartbeats 2100000

variable {l : Layer} {s t u : MachineState} {a : BitVec 256} {h : Hash}
open Uniform2752.Digest (Place)

variable {p : Place} {A : Word → Prop} {old decoded : MachineState} {n b : Nat}
  {L : MachineState → Prop} {I : MachineState → Nat → Prop} {price leafPrice : Nat}

/-- The remaining allowance pays for search after the first tip.
I describes later search states reached after resuming a declined pair. -/
def Rest (h : Hash) (l : Layer) (s : MachineState) (L : MachineState → Prop)
    (price : Nat) (I : MachineState → Nat → Prop) (t : MachineState) (k : Nat) :=
  (k = price ∧ ∃ u z, L u ∧ Initial l s u z ∧ Landed h l u z t) ∨ I t k

def Front (h : Hash) (l : Layer) (s : MachineState) (L : MachineState → Prop)
    (price : Nat) (I : MachineState → Nat → Prop) (t : MachineState) (k : Nat) :=
  (k = blocks l + price ∧ ∃ u, L u ∧ Initial l s u t) ∨ Rest h l s L price I t k

theorem begin_search : Begin l s L (Front h l s L price I) (blocks l + price) :=
  fun u _ data init => .inl ⟨rfl,u,data,init⟩

private theorem transfer_trans {r : MachineState} (a : Transfer s t) (b : Transfer t r) :
    Transfer s r :=
  ⟨b.base.trans a.base,b.saved.trans a.saved,b.count.trans a.count,a.frame.trans b.frame⟩

theorem include_first (later : Search h p l (Rest h l s L price I)) :
    Search h p l (Front h l s L price I) := by
  intro t budget front env
  rcases front with ⟨rfl,u,loaded,init⟩|resume
  · obtain ⟨z,path,out⟩ := descend h init
    have first : Rest h l s L price I z price := .inl ⟨rfl,u,t,loaded,init,out⟩
    obtain ⟨v,k,m,walk,lim,tr,stop,next⟩ := later z price first (out.transfer.env env)
    exact ⟨v,blocks l+k,m,path.trans walk,by omega,transfer_trans out.transfer tr,
      stop,fun x again => .inr (next x again)⟩
  · obtain ⟨v,k,m,walk,lim,tr,stop,next⟩ := later t budget resume env
    exact ⟨v,k,m,walk,lim,tr,stop,fun x again => .inr (next x again)⟩

theorem run (req : Request A old decoded p n b l s) (ok : ∀ x, A x → Safe x)
    (tab : allCounts (Bitmap.mem s)) (leaves : Leaves h l s L leafPrice)
    (later : Search h p l (Rest h l s L price I)) :
    ∃ t k, Run h s t k ∧ k ≤ leafPrice + blocks l + price + (LowerFrames.offers l).toNat ∧
      Report A p l s t ∧ Preserved s t := by
  obtain ⟨t,k,path,lim,report,f⟩ :=
    LowerCall.run req ok tab leaves begin_search (include_first later)
  exact ⟨t,k,path,by omega,report,f⟩

theorem piece {budget : Nat} (req : Request A old decoded p n b l s)
    (ok : ∀ x, A x → Safe x) (covers : ∀ x, CountCell x → A x)
    (tab : allCounts (Bitmap.mem old)) (leaves : Leaves h l s L leafPrice)
    (later : Search h p l (Rest h l s L price I))
    (fits : leafPrice + blocks l + price + (LowerFrames.offers l).toNat ≤ budget) :
    PaidSign.Piece image h (Report A p l s) s budget :=
  LowerCall.piece req ok covers tab leaves begin_search (include_first later) (by omega)

end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip
