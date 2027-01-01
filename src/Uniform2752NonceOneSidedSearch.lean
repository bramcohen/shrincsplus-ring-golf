import Uniform2752NoncePhysicalPair

/-! NonceOneSidedRing2752. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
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

open LowerLeaf (seedWords)
open Alias29.Images.Tree (seed128)

theorem Entry.seedAtEntry (entry : Entry y e z l n v a) : seedWords a = seed128 y.sk := by
  have key := (Alias29.Images.StartupGuard.initial_inputs SignerLog.sub y.sk y.m rfl rfl
    SignerLog.layout_ok SignerLog.size_lt_limit).key
  have same (q : Word) (hq : q = 16 ∨ q = 24) : a.getMem q = y.entry.getMem q :=
    (entry.req.extra q (.inl (.inr (.inl hq)))).trans (y.scan.carry.seed q hq)
  have hi : a.getMem 24 = y.sk.extractLsb' 192 64 :=
    (same 24 (.inr rfl)).trans (key 3 (by decide))
  have lo : a.getMem 16 = y.sk.extractLsb' 128 64 :=
    (same 16 (.inl rfl)).trans (key 2 (by decide))
  rw [seedWords,hi,lo,BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (start₂:=192) rfl]
  rfl

#print axioms Entry.seedAtEntry

namespace Payment
theorem Search.commonEntryInputs
    (left : Search x d w l m u s t) (right : Entry y e z l n v a)
    (one : t.getReg .x10 = 1)
    (lx : Launch x d w) (ly : Launch y e z) (place : x.p = y.p)
    (cx : CoeffAt x.sk r x.h) (cy : CoeffAt y.sk r y.h)
    (sx : Scheduled r H x.h) (sy : Scheduled r H y.h) :
    ∃ I, PreparedBuild x l m s I ∧ PreparedBuild y l n a I := by
  obtain ⟨sk,ix,bound⟩ := (left.actualStage one).builderInputs
  have tk := right.seedAtEntry
  have iy := right.physicalTree
  have tree : s.getReg .x11 = a.getReg .x11 := by
    apply BitVec.eq_of_toNat_eq
    rw [ix,iy,place]
  obtain ⟨t₁,qs,I,p₁,h₁,_,_,_,_,_,base,chosen⟩ := left.entry.commonBuild lx x.h
  obtain ⟨t₂,rs,J,p₂,h₂,_,_,_,_,_,base',chosen'⟩ := right.commonBuild ly y.h
  have words := builderAcross p₁ p₂ sk tk tree (by rw [ix]; exact bound) cx cy sx sy
  have same : SameDomain l I J := by
    refine ⟨h₁.1.symm.trans (p₁.tree.trans (tree.trans (p₂.tree.symm.trans h₂.1))),?_⟩
    intro f hf k hk
    exact (h₁.2.1 f hf k hk).symm.trans ((words f hf k hk).trans (h₂.2.1 f hf k hk))
  exact ⟨I,⟨t₁,qs,p₁,h₁,base,chosen⟩,t₂,rs,p₂,same.shared h₁ h₂,
    same.model h₁ base',same.model h₁ chosen'⟩

theorem Search.resultAcrossEntry (left : Search x d w l (input x l) u s t)
    (right : Entry y e z l (input y l) v a)
    (one : t.getReg .x10 = 1)
    (lx : Launch x d w) (ly : Launch y e z) (place : x.p = y.p)
    (cx : CoeffAt x.sk r x.h) (cy : CoeffAt y.sk r y.h)
    (sx : Scheduled r H x.h) (sy : Scheduled r H y.h)
    (same : ∀ q, SearchPublic q → y.h q = x.h q)
    (top : w.getMem 0x18f0 = z.getMem 0x18f0) (inc : input x l = input y l) :
    (result x l).2 = (result y l).2 := by
  obtain ⟨I,⟨_,_,ba,sa,base,chosen⟩,_,_,bb,sb,base',chosen'⟩ :=
    left.commonEntryInputs right one lx ly place cx cy sx sy
  have tree : I.tree.toNat = treeNumber x.p l := by
    rw [← sa.1,ba.tree,left.entry.physicalTree]
  obtain ⟨p,_,setup,_,_,pa⟩ := ba.setupSeek sa left.entry.counts
  obtain ⟨q,_,setup',_,_,pb⟩ := bb.setupSeek sb right.counts
  have side := (searchSide left.entry right place top inc).atSeek pa pb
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
    have eq : ∀ q ∈ rs, y.h q = x.h q := fun q hq => same q (visible q hq)
    obtain ⟨i,bx⟩ := base.run left.entry pa models
    obtain ⟨j,tx⟩ := chosen.run left.entry pa models
    obtain ⟨_,by'⟩ := base'.replayWon right pb side eq models
    obtain ⟨_,ty⟩ := chosen'.replayWon right pb side eq models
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

#print axioms Search.commonEntryInputs
#print axioms Search.resultAcrossEntry
end Payment
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
