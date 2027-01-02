import Uniform2752NonceBuilderSelected

/-! Use common logical inputs only on the valid domain. See ReaderBuilderShared2752. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Attached (Layer)
open Alias29.U2752.LogHeap.Logical (Inputs leaves)
open Alias29.U2754.Images (RawTable)
open Uniform2752.Digest (Place)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.TopReplay
  (CoeffAt Scheduled)
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000

def SameDomain (l : Layer) (I J : Inputs) : Prop :=
  I.tree = J.tree ∧
    ∀ f, f < leaves l → ∀ k, k < 9 → I.triple f k = J.triple f k

variable {l : Layer} {I J : Inputs} {s t u v d w e z a b : MachineState}
    {h H : Hash} {r : RawTable} {x y : Paid} {m n : ℕ} {qs : List Query} {p : Place}

theorem SameDomain.shared (same : SameDomain l I J) (left : Shared l I s)
    (right : Shared l J t) : Shared l I t :=
  ⟨right.1.trans same.1.symm,fun f hf k hk =>
    (right.2.1 f hf k hk).trans (same.2 f hf k hk).symm,left.2.2⟩

theorem SameDomain.model (same : SameDomain l I J) (left : Shared l I s)
    (right : ModelBuild y t l n h qs J p) : ModelBuild y t l n h qs I p := by
  obtain ⟨u,v,k,call,lim,side,counts,fields,build,shared,path⟩ := right
  exact ⟨u,v,k,call,lim,side,counts,fields,build,same.shared left shared,path⟩

def PreparedBuild (x : Paid) (l : Layer) (m : ℕ) (s : MachineState) (I : Inputs) : Prop :=
  ∃ t qs, Builder x.h l s t qs ∧ Shared l I t ∧
    ModelBuild x s l m x.h qs I (baseAt x.p l) ∧ ModelBuild x s l m x.h qs I (chosenAt x.p l)

namespace Payment
theorem Search.actualStage (a : Search x d w l m u s t) (one : t.getReg .x10 = 1) :
    StageReturn x d l s t := by
  obtain ⟨_,_,_,_,_,⟨_,call,archive⟩,_⟩ := a.selected one
  obtain ⟨k,pre,_⟩ := a.path
  exact ⟨a.entry.req,a.kept,call,a.top,archive,⟨k,pre⟩⟩

theorem Search.commonInputs
    (left : Search x d w l m u s t) (right : Search y e z l n v a b)
    (one : t.getReg .x10 = 1) (two : b.getReg .x10 = 1)
    (lx : Launch x d w) (ly : Launch y e z) (place : x.p = y.p)
    (cx : CoeffAt x.sk r x.h) (cy : CoeffAt y.sk r y.h)
    (sx : Scheduled r H x.h) (sy : Scheduled r H y.h) :
    ∃ I, PreparedBuild x l m s I ∧ PreparedBuild y l n a I := by
  obtain ⟨sk,ix,bound⟩ := (left.actualStage one).builderInputs
  obtain ⟨tk,iy,_⟩ := (right.actualStage two).builderInputs
  have tree : s.getReg .x11 = a.getReg .x11 := by
    apply BitVec.eq_of_toNat_eq
    rw [ix,iy,place]
  obtain ⟨t₁,qs,I,p₁,h₁,_,_,_,_,_,base,chosen⟩ := left.entry.commonBuild lx x.h
  obtain ⟨t₂,rs,J,p₂,h₂,_,_,_,_,_,base',chosen'⟩ := right.entry.commonBuild ly y.h
  have words := builderAcross p₁ p₂ sk tk tree (by rw [ix]; exact bound) cx cy sx sy
  have same : SameDomain l I J := by
    refine ⟨h₁.1.symm.trans (p₁.tree.trans (tree.trans (p₂.tree.symm.trans h₂.1))),?_⟩
    intro f hf k hk
    exact (h₁.2.1 f hf k hk).symm.trans ((words f hf k hk).trans (h₂.2.1 f hf k hk))
  exact ⟨I,⟨t₁,qs,p₁,h₁,base,chosen⟩,t₂,rs,p₂,same.shared h₁ h₂,
    same.model h₁ base',same.model h₁ chosen'⟩

#print axioms Search.actualStage
#print axioms Search.commonInputs
end Payment
#print axioms SameDomain.shared
#print axioms SameDomain.model
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
