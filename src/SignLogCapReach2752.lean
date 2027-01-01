import SignLogCapNext2752

/-! See docs/reduction/SignLogCapReach2752.md. -/
namespace Alias29.U2752.LogHeads.Bucket.Site
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall (Again)
open Signer.Scan.Stores.OwnerOffer (Tree)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open TopSeek (field stateAddr)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

variable {h : Hash} {b : Bool} {y : RowLabel} {d : Word}
    {z : Site} {s t start : MachineState} {ps qs : List Word} {xs ys : List RowLabel}
    {r : MachineState → MachineState → Prop}

def Returns (z : Site) (r : MachineState → MachineState → Prop) :=
  ∀ u t, r u t → u.getReg .x7 = 0 → Back z u t

theorem owner_returns (h : Hash) (l : Tree) : Returns (.owner l) (resumed h l) :=
  fun _ _ step zero => owner_back zero step.1 step.2

theorem lower_returns (h : Hash) (l : Layer) : Returns (.lower l) (Again h l) :=
  fun _ _ step zero => lower_back zero step

structure Protected (z : Site) (s t : MachineState) : Prop where
  node : t.getReg .x4 = s.getReg .x4
  step : TopSeek.field t 24 = TopSeek.field s 24
  keep : ∀ q, z.safe q → q ≠ z.rootAddr + 24 → t.getMem q = s.getMem q

theorem Reach.protectedArea (a : Reach z r b y d start ps xs s qs ys)
    (ret : Returns z r) : Protected z start s := by
  induction a with
  | initial => exact ⟨rfl,rfl,fun _ _ _ => rfl⟩
  | @next w u v t ws x rest prev scan go resume get pc ih =>
    have back := ret u v resume ((go.regs .x7 (by decide)).trans scan.row.lazy)
    have same := go.same back scan.row scan.zone
    refine ⟨get.node.trans (same.node.trans ih.node),
      get.same.bit.trans (same.bit.trans ih.step),?_⟩
    intro q safe ne
    obtain ⟨_,_,_,mem,_⟩ := go.rest
    have addr : alignToDword (Scan.cur w) = z.rootAddr+24 := by
      unfold Scan.cur
      rw [scan.zone.root]
      cases z with
      | lower l => cases l <;> decide
      | owner l => cases l <;> decide
    refine (congrFun get.mem q).trans ((back.keep _ safe).trans
      ((congrFun mem q).trans (Eq.trans ?_ (ih.keep _ safe ne))))
    exact MachineState.getMem_setMem_ne (fun e => ne (e.trans addr))

theorem Protected.exit (a : Protected z start s) (root : start.getReg .x4 = z.rootAddr)
    (endAt : Advanced z s t) (small : (TopSeek.field start 24).toNat+1 < 2^32) :
    t.getReg .x4 = z.rootAddr ∧ TopSeek.field t 28 = 0 ∧
    (TopSeek.field t 24).toNat = (TopSeek.field start 24).toNat + 1 ∧
    ∀ q, z.safe q → q ≠ z.rootAddr+24 → t.getMem q = start.getMem q := by
  have cur := a.node.trans root
  refine ⟨endAt.frame.trans cur,endAt.cleared,?_,?_⟩
  · rw [endAt.incremented (by rw [a.step]; exact small),a.step]
  · intro q safe ne
    exact (endAt.keep q (by unfold stateAddr; rw [cur]; exact ne)).trans (a.keep _ safe ne)

end Alias29.U2752.LogHeads.Bucket.Site
