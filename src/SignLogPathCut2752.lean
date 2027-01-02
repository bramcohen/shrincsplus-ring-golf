import SignLogResumeWrite2752
import SignLogPathPrefix2752
import SignLogPathReport2752

/-! See docs/reduction/SignLogPathPrefix2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.PathWindow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv (Steps)
open Alias29.U2752.Signer.Scan
open Attached (Inputs lower Handoff Layer resultPC pathPC revealSteps advanceCost markBase count)
open Attached.Route (Request Report Following row cursor)
open TargetStages (stop successPC)
open TargetStages.Issue (Prefix TreePath ownerStop)
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

variable {s t u v old decoded : MachineState} {h : Hash} {l : Layer} {p : Place}
    {r k n b : ℕ} {pairs : Lower.Pairs}

def nextStop : Layer → MachineState → Prop
  | .ht2 => stop .ht1
  | .ht1 => stop .ht0
  | .ht0 => ownerStop

theorem cut_framed_steps (h : Hash) (a : Inputs l r k pairs s) (pc : s.pc = resultPC l)
    (hit : s.getReg .x10 = 1) :
    ∃ t j, TreePath h l s t j ∧ j ≤ 684*Lower.depth (lower l) r+682 ∧
      Lower.Output (lower l) r k pairs s t ∧ HT3.PathFrame s t ∧
      ∃ c, Steps image s j c t := by
  let u := Attached.out s (pathPC l)
  have up : u.pc = Lower.entry (lower l) := by cases l <;> rfl
  have trail : Lower.Trail (lower l) r pairs u := ⟨a.trail.child,a.trail.other,a.trail.next⟩
  obtain ⟨t,j,c,run,cap,_,res,mid⟩ := Lower.to_reveal_framed up a.base a.bound a.row a.cursor a.room
    a.left a.right trail a.table
  have here : Inside u := start (by rw [up]; cases l <;> decide)
  have last : t.pc = successPC l := res.pc
  have beginCall := selected_both h pc hit
  exact ⟨t,3+j,⟨beginCall.2.trans (before_reveal here run last),last⟩,
    by omega,⟨res.pc,res.base,res.strip,res.lo,res.hi,res.target,res.leafNonce,res.path,res.frame⟩,mid,
    _,beginCall.1.trans (transport here run)⟩

theorem cut_framed (h : Hash) (a : Inputs l r k pairs s) (pc : s.pc = resultPC l)
    (hit : s.getReg .x10 = 1) :
    ∃ t j, TreePath h l s t j ∧ j ≤ 684*Lower.depth (lower l) r+682 ∧
      Lower.Output (lower l) r k pairs s t ∧ HT3.PathFrame s t := by
  obtain ⟨t,j,path,cap,out,mid,_⟩ := cut_framed_steps h a pc hit
  exact ⟨t,j,path,cap,out,mid⟩

#print axioms cut_framed_steps

theorem cut (h : Hash) (a : Inputs l r k pairs s) (pc : s.pc = resultPC l)
    (hit : s.getReg .x10 = 1) :
    ∃ t j, TreePath h l s t j ∧ j ≤ 684*Lower.depth (lower l) r+682 ∧
      Lower.Output (lower l) r k pairs s t := by
  obtain ⟨t,j,run,b,res,mid⟩ := cut_framed h a pc hit
  exact ⟨t,j,run,b,res⟩

theorem away {x : Word} (w : Attached.Route.Keep retryExtra x) :
    x ≠ 0x18f8 ∧ (x.toNat < 0x70000 ∨ x.toNat = 0x70010 ∨
      (0x70c90 ≤ x.toNat ∧ x.toNat < 0x710e0) ∨ 0xff6000 ≤ x.toNat) := by
  rcases w with (d|d)|d|(((d|d)|(rfl|rfl)|pack)|⟨i,hi,rfl⟩)|c|e
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at d
    rcases d with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · exact ⟨by rintro rfl; exact absurd d (by decide),.inr (.inr (.inr d))⟩
  · unfold Bitmap.Region at d
    exact ⟨by rintro rfl; exact absurd d (by decide),.inl (by omega)⟩
  · exact ⟨by rintro rfl; exact absurd d (by decide),.inl (by omega)⟩
  · exact ⟨by rintro rfl; exact absurd d (by decide),.inr (.inr (.inr (by omega)))⟩
  · decide
  · decide
  · have range := pack.bounds
    exact ⟨by rintro rfl; exact absurd range (by decide),by omega⟩
  · have band := region_band (q := BitVec.ofNat 64 (0x58200 + 8*i))
      (.inr (.inr ⟨i,hi,rfl⟩))
    exact ⟨by intro e; rw [e] at band; exact absurd band (by decide),.inl band.2⟩
  · simp only [Attached.Route.Counter,List.mem_cons,List.not_mem_nil,or_false] at c
    rcases c with rfl|rfl|rfl|rfl|rfl <;> decide
  · rcases e with d|d|rfl
    · exact ⟨by rintro rfl; exact absurd d (by decide),.inl (by omega)⟩
    · exact ⟨by rintro rfl; exact absurd d (by decide),.inl (by omega)⟩
    · decide

theorem suffix (h : Hash) (a : Inputs l r k pairs s)
    (path : Lower.Output (lower l) r k pairs s t) (mid : HT3.PathFrame s t) :
    ∃ v, Prefix image h (nextStop l) t v (revealSteps l + advanceCost l) ∧
      Handoff l r k pairs s v ∧ LowerFrame s t ∧ LowerFrame t v := by
  obtain ⟨u,copy,here,x2,frame,marks⟩ := a.reveal path
  obtain ⟨v,call,jump,base,pad⟩ := Attached.advance here x2
  have out := Attached.assemble a path frame marks jump base pad
  have fr : LowerFrame t v := by
    apply LowerFrame.of_full
    intro x hx
    obtain ⟨ne,bound⟩ := away hx
    have lim := Attached.mark_bounds l
    exact (pad x ne).trans (frame x (by omega))
  have pads : PathWire.SamePads s v := by
    apply (PathWire.same_of_frame mid).trans
    apply PathWire.same_of_range
    intro x lo _
    have := Attached.mark_bounds l
    exact (pad x (by rintro rfl; exact absurd lo (by decide))).trans (frame x (by omega))
  have prev : LowerFrame s t :=
    (LowerFrame.handoff out pads).trans
      (LowerFrame.of_full (fun x hx => (fr.full x hx).symm))
  have safe : ∀ z : MachineState, Direct.inside interior z.pc → ¬ nextStop l z := by
    intro z hz
    cases l with
    | ht2 => exact avoid hz .ht1
    | ht1 => exact avoid hz .ht0
    | ht0 => exact avoid_owner hz
  have go : ¬ nextStop l t := by
    cases l <;> simp only [nextStop,stop,ownerStop,path.pc] <;> decide
  have first : Direct.inside revealWindows t.pc := by rw [path.pc]; cases l <;> decide
  exact ⟨v,reveal_prefix safe first go (copy.trans call),out,prev,fr⟩

theorem report_cut (h : Hash) (req : Request retryExtra old decoded p n b l s)
    (back : Report retryExtra p l s t) (hit : t.getReg .x10 = 1) :
    ∃ u v j pairs, TreePath h l t u j ∧ j ≤ 684*Attached.Route.depth p l+682 ∧
      Lower.Output (lower l) (row p l) (cursor p l) pairs t u ∧
      Prefix image h (nextStop l) u v (revealSteps l + advanceCost l) ∧
      Handoff l (row p l) (cursor p l) pairs t v ∧
      Following retryExtra old decoded p n b l v ∧ LowerFrame s u ∧ LowerFrame u v := by
  have prev := req.toSaved.move back.frame back.base
  obtain ⟨cur,pairs,pick⟩ := back.selected hit
  have a := pick.inputs prev (cur.trans req.cursor)
  obtain ⟨u,j,path,cost,out,mid⟩ := cut_framed h a back.back hit
  obtain ⟨v,pre,done,fr,last⟩ := suffix h a out mid
  exact ⟨u,v,j,pairs,path,cost,out,pre,done,following prev done (fr.trans last),
    (LowerFrame.of_full back.frame).trans fr,last⟩

end Alias29.U2752.SignerLog.Scan.PathWindow
