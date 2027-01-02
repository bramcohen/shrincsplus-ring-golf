import Uniform2752NonceBuilderShared
import Uniform2752NonceHitUnique
import Uniform2752NoncePublicTogether
import Uniform2752NonceReplayWon
import ReaderInstalledSelectedResult2752

/-! Identify both actual search callbacks under a common heap. See ReaderPhysicalPair2752. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Attached (Layer)
open Attached.Route.LowerCall (Preserved Safe)
open Alias29.U2752.LogHeap.Logical (Inputs Heap shape_zero links_zero)
open Alias29.U2752.LogHeap.Logical.Traverse
  (Won OffersAt PublicOffers SearchPublic togetherPublic treeNumber zeroArchive)
open Alias29.U2754.Images (RawTable)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.TopReplay
  (CoeffAt Scheduled)
open Issue (Prefix)
open PathWindow (HitAt hit_unique)
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 24000

variable {x y : Paid} {l : Layer} {d w u s t e z v a b c : MachineState}
  {m n : ℕ} {I : Inputs} {G : Heap} {r : RawTable} {H : Hash}

theorem Search.hitAt (q : Search x d w l m u s t) (one : t.getReg .x10 = 1) :
    ∃ i, HitAt x.h l s t i := by
  obtain ⟨i,path,_⟩ := q.path
  obtain ⟨_,_,_,_,picked,_,_⟩ := q.selected one
  have prev := q.entry.req.toSaved.move q.report.frame q.report.base
  have data := picked.inputs prev ((q.report.selected one).1.trans q.entry.req.cursor)
  exact ⟨i,path,q.report.back,one,_,_,_,data⟩

theorem Search.identify (q : Search x d w l m u s t) (one : t.getReg .x10 = 1)
    (path : Prefix image x.h (stop l) s c n) (frame : Preserved s c)
    (won : Won l I G c) : Won l I G t := by
  obtain ⟨_,actual⟩ := q.hitAt one
  obtain ⟨_,picked,_,_⟩ := won.shared won x.p
  have saved := q.entry.req.toSaved.move (frame.frame Offers.extra_safe) won.base
  have data := picked.inputs saved
    ((frame 0x1908 (by unfold Safe; decide)).trans q.entry.req.cursor)
  have built : HitAt x.h l s c n := ⟨path,won.pc,won.one,_,_,_,data⟩
  rw [(hit_unique actual built).2]
  exact won

theorem searchSide (left : Entry x d w l m u s) (right : Entry y e z l n v a)
    (place : x.p = y.p) (top : w.getMem 0x18f0 = z.getMem 0x18f0)
    (inc : m = n) : CallSide l s a := by
  have ls : Preserved s s := fun _ _ => rfl
  have rs : Preserved a a := fun _ _ => rfl
  refine ⟨?_,?_,?_,left.req.pad.trans right.req.pad.symm,?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [left.callbackDigit ls,right.callbackDigit rs,place]
  · apply BitVec.eq_of_toNat_eq
    rw [left.callbackUpper ls,right.callbackUpper rs,place]
  · by_cases high : l = .ht2
    · subst l
      rw [show s = w from left.prior,show a = z from right.prior,top]
    · apply BitVec.eq_of_toNat_eq
      exact (left.target.resolve_left (fun e => high e.1)).trans
        (inc.trans (right.target.resolve_left (fun e => high e.1)).symm)
  · rw [left.req.cursor,right.req.cursor,place]

theorem Search.commonWon (left : Search x d w l (input x l) u s t)
    (right : Search y e z l (input y l) v a b)
    (one : t.getReg .x10 = 1) (two : b.getReg .x10 = 1)
    (lx : Launch x d w) (ly : Launch y e z) (place : x.p = y.p)
    (cx : CoeffAt x.sk r x.h) (cy : CoeffAt y.sk r y.h)
    (sx : Scheduled r H x.h) (sy : Scheduled r H y.h)
    (same : ∀ q, SearchPublic q → y.h q = x.h q)
    (top : w.getMem 0x18f0 = z.getMem 0x18f0) (inc : input x l = input y l) :
    (∃ (I : Inputs) (G : Heap), Won l I G t ∧ Won l I G b) ∧
      (result x l).2 = (result y l).2 := by
  obtain ⟨I,⟨_,_,ba,sa,base,chosen⟩,_,_,bb,sb,base',chosen'⟩ :=
    left.commonInputs right one two lx ly place cx cy sx sy
  have tree : I.tree.toNat = treeNumber x.p l := by
    rw [← sa.1,ba.tree,left.entry.physicalTree]
  obtain ⟨p,_,setup,_,_,pa⟩ := ba.setupSeek sa left.entry.counts
  obtain ⟨q,_,setup',_,_,pb⟩ := bb.setupSeek sb right.entry.counts
  have side := (searchSide left.entry right.entry place top inc).atSeek pa pb
  have permit : OffersAt x.p l p := fun _ fr => left.entry.callbackAllowed (pa.frame.trans fr)
  have pub : PublicOffers l p := fun _ fr => left.entry.callbackPublic (pa.frame.trans fr)
  obtain ⟨tag,rs,c,_,run,_,visible,models⟩ := togetherPublic x.h tree pa.seek
    (pa.caller sa left.entry.req.pad).1 permit pub (shape_zero l) rfl (links_zero l) .empty zeroArchive
  cases tag with
  | none =>
    obtain ⟨_,model⟩ := base.run left.entry pa models
    obtain ⟨_,path,_,room⟩ := model.path
    obtain ⟨pc,zero,_⟩ := model.result
    exact absurd ((flag x l).mp (left.tag.mpr one)) (base_zero path pc zero (by omega))
  | some G =>
    obtain ⟨_,peer⟩ := models q pb.seek (pb.caller sb right.entry.req.pad).1 side
    obtain ⟨_,pre,_,_⟩ := ba.path
    obtain ⟨_,pre',_,_⟩ := bb.path
    obtain ⟨_,last,_,_⟩ := run.path
    obtain ⟨_,last',trace,_⟩ := peer.path
    have back := (Issue.replay (h₂ := y.h) last' trace (fun q hq => same q (visible q hq))).1
    refine ⟨⟨I,G,left.identify one (pre.trans (setup.trans last)) (pa.frame.trans run.frame)
      run.result.1,right.identify two (pre'.trans (setup'.trans back))
      (pb.frame.trans peer.frame) peer.result.1⟩,?_⟩
    have eq : ∀ q ∈ rs, y.h q = x.h q := fun q hq => same q (visible q hq)
    obtain ⟨i,bx⟩ := base.run left.entry pa models
    obtain ⟨j,tx⟩ := chosen.run left.entry pa models
    obtain ⟨_,by'⟩ := base'.replayWon right.entry pb side eq models
    obtain ⟨_,ty⟩ := chosen'.replayWon right.entry pb side eq models
    have wb : Won l I G i := bx.result.1
    have wt : Won l I G j := tx.result.1
    obtain ⟨_,f,_,_⟩ := wb.shared wb (baseAt x.p l)
    obtain ⟨_,g,_,_⟩ := by'.result.shared by'.result (baseAt y.p l)
    obtain ⟨_,h,k,cells⟩ := wt.shared ty.result x.p
    rw [place] at k
    exact selectedAcross place (bx.selected f rfl (by cases l <;> rfl))
      (tx.selected h (by cases l <;> rfl) rfl)
      (by'.selected g rfl (by cases l <;> rfl))
      (ty.selected k (by cases l <;> rfl) rfl) cells

#print axioms Search.hitAt
#print axioms Search.identify
#print axioms searchSide
#print axioms Search.commonWon
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment
