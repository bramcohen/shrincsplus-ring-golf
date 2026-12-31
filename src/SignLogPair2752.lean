import SignLogInsert2752

/-! See docs/reduction/SignLogTipDraw2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.PathWindow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan.Attached (Layer)
open Alias29.U2752.Signer.Scan.Attached.Route.LowerCall
open LowerFrames (tipPC seekPC cut addr w)
open TargetStages (stop)
open TargetStages.Issue (Prefix TracePrefix)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

open TopSeek (word first field loc)
open Tip (parentPtr siblingPtr firstAnswer secondAnswer SavedAt Vacant matched)
open LogHeap (lists)
variable {l : Layer} {s t u v z y x m : MachineState} {h : Hash}

def seekBlocks (l : Layer) : Walk.Blocks := [(seekPC l,LogHeap.Seek.words l)]

theorem old_seek (l : Layer) : Walk.Placed Signer.image (seekBlocks l) := by
  cases l <;> exact ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,trivial⟩

theorem branch_matched (l : Layer) :
    TopSeek.Matched (LogHeap.Seek.block l) (seekPC l) (matched l) := by
  intro s pc valid
  obtain ⟨t,run,rest⟩ := (LowerFrames.site l).matched pc valid
  have ok : Walk.test (seekBlocks l) 5 s.pc := by rw [pc]; cases l <;> decide +kernel
  exact ⟨t,(Walk.transfer l (im := LogHeap.Seek.block l) (old_seek l)
    ⟨LogHeap.Seek.placed l,trivial⟩ ok run le_rfl).1,rest⟩

theorem SiblingSaved.match_pair (save : SiblingSaved h l u y x) :
    ∃ m, Steps (LogHeap.Seek.block l) x 25 25 m ∧ m.pc = loc (seekPC l) (matched l) ∧
      TopSeek.AfterOne (parentPtr l) (headSlot l) (rightSlot l) x m := by
  have left : x.getReg .x4 ^^^ 64 = addr (LowerFrames.cut l) := by rw [save.node]; cases l <;> rfl
  apply (LogHeap.Seek.shared l).one_draw (branch_matched l) save.pc save.mode
    save.parent save.step
  · rw [save.node]; unfold TopSeek.Span; cases l <;> decide
  · unfold TopSeek.Span; cases l <;> decide
  · rw [left]; unfold TopSeek.Span; cases l <;> decide
  · rw [left]; exact save.left
  · rw [save.node]; exact save.start
  · exact ⟨(head_span l).2.2,le_trans (Nat.add_le_add_right (head_span l).2.1 32) (by decide)⟩
  · exact ⟨(right_span l).2.2,(right_span l).2.1.trans (by decide)⟩
  · change (extractWord32 (x.getMem (rightSlot l + 24)) 0).zeroExtend 64 =
      (extractWord32 (x.getMem (headSlot l + 24)) 0).zeroExtend 64
    rw [save.flags,save.label]

structure MatchedPair (h : Hash) (l : Layer) (u s t z v y x m : MachineState) : Prop
    extends DrawnPair h l u s t z v y where
  inserted : SiblingSaved h l u y x
  pc : m.pc = loc (seekPC l) (matched l)
  ordered : TopSeek.AfterOne (parentPtr l) (headSlot l) (rightSlot l) x m

theorem DrawnPair.match_prefix (d : DrawnPair h l u s t z v y) :
    ∃ x m k, Prefix image h (stop l) y m k ∧ TracePrefix h (stop l) y m k [] ∧
      k ≤ 48 ∧ MatchedPair h l u s t z v y x m ∧ LowerFrame y m := by
  obtain ⟨x,k,r,c,b,save,fr⟩ := d.insert
  obtain ⟨m,run,pc,out⟩ := save.match_pair
  have clear : ∀ a : MachineState, (seekPC l).toNat ≤ a.pc.toNat →
      a.pc.toNat < (seekPC l).toNat + 4 * (LogHeap.Seek.words l).length → ¬ stop l a := by
    intro a lo hi
    have band := And.intro lo hi
    rintro (e|e|e) <;> rw [e] at band <;> cases l <;> exact absurd band (by decide)
  obtain ⟨last,trace⟩ := (slice_run (LogHeap.Seek.installed l) clear run).2.sound h
  refine ⟨x,m,k+25,r.trans last,c.trans trace,by omega,⟨d,save,pc,out⟩,
    fr.trans (LowerFrame.of_full ?_)⟩
  intro a ha
  have band := (away ha).2
  apply out.keep
  rintro rfl
  cases l <;> exact absurd band (by decide)

theorem first_pair (h : Hash) (f : LogHeap.First l u s) :
    ∃ t z v y x m n, Prefix image h (stop l) s m n ∧
      TracePrefix h (stop l) s m n
        ((LowerFrames.Packet.query l u :: extraCalls l (replied l h u s)
          (h (LowerFrames.Packet.query l u))) ++ drawCalls l h v) ∧
      n ≤ 236 ∧ MatchedPair h l u s t z v y x m ∧ LowerFrame s m := by
  obtain ⟨t,z,v,k,r,c,b,out,save,next,fr⟩ := to_sibling h f
  obtain ⟨y,r',c',sib,fr'⟩ := sibling_draw next save out f
  have d : DrawnPair h l u s t z v y := ⟨f,out,save,next,sib⟩
  obtain ⟨x,m,j,p,q,cap,pair,frame⟩ := d.match_prefix
  refine ⟨t,z,v,y,x,m,_,(r.trans r').trans p,?_,?_,pair,(fr.trans fr').trans frame⟩
  · simpa only [List.append_nil] using (c.trans c').trans q
  · have bound : Tip.replySteps l ≤ 29 := by cases l <;> decide
    unfold Tip.drawSteps
    omega

end Alias29.U2752.SignerLog.Scan.PathWindow
