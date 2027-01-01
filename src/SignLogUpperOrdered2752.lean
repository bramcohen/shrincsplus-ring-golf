import SignLogUpperPredict2752

/-! See SignLogUpperPredict2752.md. -/
namespace Alias29.U2752.LogHeap.Logical.Upper
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall (parent Transfer Preserved Stop Again kept Safe)
open Signer.Scan.Stores.UpperOffer (query regs Outside)
open Signer.Scan.Stores.UpperOffer.Callback (Veto Away Unchanged)
open SignerLog.Scan
open SignerLog.Scan.TargetStages (stop)
open SignerLog.Scan.TargetStages.Issue (Prefix)
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open Alias29.Shortage (Ans)
open LowerFrames (w count cut choose)
open Traverse
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

variable {ι : Type} {l : Layer} {I : Inputs} {h : Hash} {o s t : MachineState} {p : Place}
    {f : ι → Ans} {A : Config → List ι → Prop} {x : ι} {xs : List ι} {c : Config}

def Waiting (l : Layer) (I : Inputs) (o : MachineState) (A : Config → List ι → Prop)
    (s : MachineState) (b : ℕ) (xs : List ι) : Prop :=
  ∃ c, Entry l I c s ∧ A c xs ∧ Preserved o s ∧ s.getMem 0xb2008 = I.tree ∧
    potential l c.H + 59 * xs.length ≤ b

theorem Predicts.ordered (P : Predicts l I h o f A) {target : Fin (newCT (parent l).idx)}
    (carry : (o.getMem 0x18f0).toNat = target.val) (p : Place) :
    Offers.Ordered h p l target f (Waiting l I o A) := by
  rintro s b x xs ⟨c,a,front,frame,tree,budget⟩ _
  obtain ⟨z,t,k,head,done,hit,links,path,tr,pad,saved,cost⟩ := P.search a front
  obtain ⟨clear,read,next⟩ := P.emit z x xs t head done hit (frame.trans tr.frame)
  obtain ⟨u,jump,pc,rg,mem⟩ := hit.jump
  have same : Same u t := ⟨rg,mem⟩
  have hold : Preserved t u := fun q _ => same.mem q
  have tr' : Transfer s u :=
    ⟨(rg _).trans tr.base,(same.mem _).trans tr.saved,(same.mem _).trans tr.count,
      tr.frame.trans hold⟩
  have snap : regs u = regs t := by unfold regs; simp only [rg]
  let rest := potential l z.H + 59 * xs.length
  refine ⟨u,k+1,rest,path.trans (jump.sound h).1,?_,tr',?_,?_,pc,?_,?_,?_,?_⟩
  · rw [List.length_cons] at budget
    unfold rest
    omega
  · unfold Offers.pad
    rw [same.mem,pad]
  · obtain ⟨pairs,trail⟩ := trail_of_links p hit links
    exact ⟨(rg _).trans hit.real.regs.control,.inr pc,fun _ _ => snap ▸ hit.pair,
      fun _ _ _ => ⟨pairs,trail_congr trail rg mem⟩⟩
  · unfold Veto
    rw [snap]
    intro bad
    exact Bool.noConfusion (clear.symm.trans (hit.veto_iff.mp bad))
  · rw [(frame.trans tr'.frame) 0x18f0 (by unfold Safe; decide),carry]
  · rw [query_congr (parent l) same]
    exact read
  · intro v ag
    have sv := (same.mem 0xb2008).trans (saved.trans tree)
    have at0 := again_seek hit same ag sv
    refine ⟨⟨z.H,.seek,L₀⟩,⟨⟨⟨at0,trivial,hit.shape⟩,fun e => by cases e⟩,
      at0.real,links,?_⟩,next,(frame.trans tr'.frame).trans (Signer.Scan.Attached.Route.LowerCall.kept ag.done),
      (ag.done.frame _ (by unfold Away Signer.Scan.Stores.UpperOffer.Outside Unchanged; decide) (by decide)).trans sv,le_rfl⟩
    change (if z.H.top.cur ≠ 0 then (76 : ℤ) else 18) ≤ 76
    split <;> omega

#print axioms Predicts.ordered
end Alias29.U2752.LogHeap.Logical.Upper
