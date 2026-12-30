import SignLogCapReenter2752
import SignLogRetryHandoff2752

/-! See docs/reduction/SignLogCapTopEnter2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.Offers.Reentry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Attached.Route (Frame Request index_word)
open Attached.Route.LowerCall (parent)
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open Alias29.Shortage (Ans)
open LogCap (extra)
open TargetStages (canonical canonical_saved start stop pay paid_decode)
open TargetStages.Issue (Prefix)
open PathWindow (slice slice_run)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

private def topBand := (image.code.drop 327).take 475

private theorem topCode : HT3.WalkCode (slice 0x151c topBand) :=
  ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,
    CodeAt.of_take (by decide) (by decide) (by decide) rfl⟩

private theorem topSite : CodeAt image 0x151c topBand :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

private theorem heap {tree v : MachineState} (data : SavedPath.Data tree v) (p : Place) :
    SavedPath.Data tree (canonical v p) := by
  apply data.transfer
  intro x hx
  have low : 0x50040 ≤ x.toNat := by unfold SavedPath.region at hx; omega
  let a := BitVec.ofNat 256 p.1.val
  refine Eq.trans (Stores.attached_frame' (t := pay v 0 a p) rfl rfl
    (paid_decode v 0 a p).1 x ?_) ?_
  · refine ⟨by unfold Alias29.Images.Fields.Outside; omega,?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> exact absurd hx (by unfold SavedPath.region; decide)
  · simp only [pay,MachineState.getMem_setPC,MachineState.getMem_setReg,MachineState.writeWords]
    iterate 6 rw [MachineState.getMem_setMem_ne (by rintro rfl; exact absurd low (by decide))]

variable {p : Place} {v tree : MachineState} {g : Hash} {mark : Uniform2752.Digest.Mark}

theorem top_request (input : ShrincsGolf.Input sub.sizes .sign)
    (ready : LogCap.Ready (initialState sub .sign input) tree g mark 0 0 v)
    (h : Hash) (zero : p.1.val = 0) :
    let d := canonical v p
    ∃ t j, Prefix image h (stop .ht2) d t j ∧ j ≤ 5523 ∧
      Request extra d d p (2^25-1) 25 .ht2 t ∧ allCounts (Bitmap.mem t) ∧
      HT3.Output p.2.2.2.val d t := by
  intro d
  obtain ⟨fs,scan⟩ := ready
  have high := scan.carry.high
  have paid : v.getMem 0x18d8 = 0 := BitVec.eq_of_toNat_eq scan.paid
  obtain ⟨saved,tab⟩ := canonical_saved input high scan.ix paid scan.carry.counts p zero
  have pc : d.pc = 0x1b48 := (paid_decode v 0 (BitVec.ofNat 256 p.1.val) p).2
  have data := heap scan.carry.path p
  obtain ⟨t,j,c,run,lim,_,out,path⟩ := HT3.to_ht2_framed_of_code topCode pc saved.base
    p.2.2.2.isLt saved.coords.row saved.coords.cursor data.children data.table.top
  have clear : ∀ u : MachineState, (0x151c : Word).toNat ≤ u.pc.toNat →
      u.pc.toNat < (0x151c : Word).toNat + 4 * topBand.length → ¬ stop .ht2 u := by
    intro u lo hi
    rintro (eq|eq|eq)
    · rw [eq] at hi
      exact absurd hi (by decide)
    · rw [eq] at lo
      exact absurd lo (by decide)
    · rw [eq] at lo
      exact absurd lo (by decide)
  have pre := ((slice_run topSite clear run).2.sound h).1
  have frame : Frame extra d t := retry_top out path
  refine ⟨t,j,pre,lim,⟨saved.move frame out.base,out.pc,out.link,?_,out.pad,out.path⟩,
    tab.preserve ?_,out⟩
  · rw [index_word frame]
    exact out.index
  · intro x hx
    have bound := hx.bounds
    apply out.frame
    refine ⟨.inl (by omega),?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> exact absurd bound (by decide)

theorem top_prepared {ι : Type} {h : Hash} {c : Fin (newCT (parent .ht2).idx)}
    {f : ι → Ans} {xs : List ι} (input : ShrincsGolf.Input sub.sizes .sign)
    (ready : LogCap.Ready (initialState sub .sign input) tree g mark 0 0 v)
    (zero : p.1.val = 0) (target : ℕ)
    (body : ∀ t, Request extra (canonical v p) (canonical v p) p (2^25-1) 25 .ht2 t →
      allCounts (Bitmap.mem t) → HT3.Output p.2.2.2.val (canonical v p) t →
      OrderedAfter h p .ht2 c f xs t) :
    Prepared h p .ht2 c f xs (start v p target .ht2) := by
  obtain ⟨t,j,pre,lim,req,tab,out⟩ := top_request input ready h zero
  exact ⟨t,_,_,_,_,j,pre,by omega,req,tab,body t req tab out⟩

#print axioms topCode
#print axioms topSite
#print axioms heap
#print axioms top_request
#print axioms top_prepared
end Alias29.U2752.SignerLog.Scan.Offers.Reentry
