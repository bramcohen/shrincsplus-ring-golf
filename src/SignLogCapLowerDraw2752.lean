import SignLogCapBoundary2752

/-! See docs/reduction/SignLogCapLowerDraw2752.md. -/
namespace Alias29.U2752.LogHeads.Bucket.Site
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall (parent)
open SignerLog.Scan.Offers (Arrives boundary)
open SignerLog.Scan.OfferWire (lowerModel)
open Uniform2752.GiveUp.LogRows.Orders (pack)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open TopSeek (field stateAddr)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

variable {l : Layer} {p : Place} {c : Fin (newCT (parent l).idx)} {h : Hash} {d : Word}
    {ps : List Word} {xs : List RowLabel} {s u t : MachineState}
    {b : Bool} {y : RowLabel} {P : MachineState → Prop}

theorem LowerFrame.move (f : LowerFrame l p c s ps) (node : t.getReg .x4 = s.getReg .x4)
    (twins : t.getReg .x26 = s.getReg .x26)
    (same : ∀ q : Word, q.toNat < 0x18f8 → t.getMem q = s.getMem q) :
    LowerFrame l p c t ps := by
  refine ⟨node.trans f.node,?_,?_,f.others,twins.trans f.twins⟩
  · constructor
    · rw [same _ (by decide)]
      exact f.fields.pos
    · intro i
      rw [same _ (by fin_cases i <;> decide)]
      exact f.fields.digitAt i
  · rw [same _ (by decide)]
    exact f.carry

theorem LowerFrame.exit (f : LowerFrame l p c s ps) (adv : Advanced (.lower l) s t) :
    LowerFrame l p c t [] := by
  have addr : stateAddr s = 0x92058 := by
    unfold stateAddr
    rw [f.node]
    rfl
  have next := f.move adv.frame (adv.regs .x26 (by decide)) (by
    intro q hq
    apply adv.keep
    rw [addr]
    rintro rfl
    exact absurd hq (by decide))
  exact ⟨next.node,next.fields,next.carry,by simp,next.twins⟩

theorem Fresh.lowerSweep (fresh : Fresh (.lower l) s b y ps d xs)
    (pre : Arrives h l u s) (start : LowerFrame l p c (raised s) ps)
    (small : (TopSeek.field (raised s) 24).toNat+1 < 2^32)
    (finish : ∀ v t, Arrives h l v t → Boundary (.lower l) (raised s) t →
      LowerFrame l p c t [] → P v) :
    ∃ B, Sweep (lowerModel h p l c) h (boundary l)
      (fun x => pack (ordered b x y)) P B ∧ B u xs := by
  obtain ⟨w,path,get,scan,_⟩ := fresh.scan h
  have frame := start.move get.node (get.regs .x26 (by decide)) (fun q _ => congrFun get.mem q)
  obtain ⟨k,lead⟩ := pre
  have init := lower_start (h := h) (s := u) ⟨k+15,lead.trans path⟩ scan frame
  refine ⟨_,lower_block.sweep ?_,init⟩
  intro v last
  obtain ⟨z,qs,t,walk,seen,ready,f,adv⟩ := last.next
  have area := seen.protectedArea (lower_returns h l)
  have exit := area.boundary frame.node ready.row f.twins adv (by rw [get.same.bit]; exact small)
  exact finish v t walk (exit.before get) (f.exit adv)

end Alias29.U2752.LogHeads.Bucket.Site
