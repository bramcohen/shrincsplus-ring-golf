import SignLogCapResumed2752

/-! See docs/reduction/SignLogCapReframe2752.md. -/
namespace Alias29.U2752.LogHeads.Bucket.Site
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Stores
open Signer.Scan.Stores.OwnerOffer (Tree count)
open Signer.Scan.Stores.OwnerOffer.Callback (Done Resume)
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall (Again parent)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open SignerLog.Scan.OfferWire (FieldsAt)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

variable {s t u w : MachineState} {ps : List Word} {d : Word} {p : Place}
    {x y : RowLabel} {xs : List RowLabel} {b : Bool} {h : Hash}
    {l : Tree} {reply : BitVec 256}

private theorem more (zero : u.getReg .x7 = 0) (done : Done l u t reply)
    (resume : Resume l u t) : count t ≠ 0 := by
  have seek := (owner_back zero done resume).pc
  have no (r : Word) (e : OwnerOffer.Callback.Back l t r) : False := by
    have eq := e.1.symm.trans seek
    cases l <;> exact absurd eq (by decide)
  rw [done.debit]
  cases done.exit with
  | stop _ e => exact False.elim (no _ e)
  | last _ _ e => exact False.elim (no _ e)
  | resume _ positive _ => exact positive
  | veto _ _ e => exact False.elim (no _ e)
  | select _ _ e _ => exact False.elim (no _ e)

private theorem fields (a : FieldsAt u p)
    (fixed : ∀ q : Word, q.toNat < 0x18f8 → w.getMem q = u.getMem q) : FieldsAt w p := by
  constructor
  · rw [fixed _ (by decide)]
    exact a.pos
  · intro i
    rw [fixed _ (by fin_cases i <;> decide)]
    exact a.digitAt i

private theorem entries {E : Word → Prop} (all : ∀ q ∈ ps, E q) :
    ∀ q ∈ ps.tail, E q := by
  cases ps with
  | nil => exact all
  | cons a as => exact fun q hq => all q (List.mem_cons_of_mem a hq)

theorem AtScan.owner_frame {c : Fin (newCT 0)}
    (a : AtScan (.owner l) s b y ps d (x::xs)) (f : OwnerFrame l p c s ps)
    (ptr : s.getReg .x20 = source s)
    (go : Routed (.owner l) s u b y x ps d xs) (done : Done l u t reply)
    (resume : Resume l u t) (get : Reload t w) : OwnerFrame l p c w ps.tail := by
  have zero := (go.regs .x7 (by decide)).trans a.row.lazy
  have back := owner_back zero done resume
  have keep := go.owner f
  have same := go.same back a.row a.zone
  have low (q : Word) (hq : q.toNat < 0x18f8) : w.getMem q = u.getMem q := by
    refine (congrFun get.mem q).trans (done.frame _ ?_ ?_)
    · unfold OwnerOffer.Callback.Away OwnerOffer.Outside
      refine ⟨by omega,by omega,by omega,?_⟩
      rintro rfl
      exact absurd hq (by decide)
    · rintro rfl
      exact absurd hq (by decide)
  have debit : count w = count t := by
    unfold count MachineState.getWord32 MachineState.getMem
    rw [get.mem]
  have link : t.getMem 0x100000 = u.getMem 0x100000 := by
    apply done.frame
    · unfold OwnerOffer.Callback.Away OwnerOffer.Outside
      decide
    · decide
  refine ⟨get.node.trans (same.node.trans f.node),(get.regs .x3 (by decide)).trans resume.ctrl,
    (get.regs .x2 (by decide)).trans done.base,(congrFun get.mem _).trans (link.trans keep.ready.link),
    ?_,fields keep.fields low,?_,?_,?_,entries f.others,?_⟩
  · intro k hk j hj
    rw [MachineState.getMem,get.mem]
    exact done.table keep.ready.table k hk j hj
  · rw [low _ (by decide)]
    exact keep.carry
  · rw [debit]
    exact more zero done resume
  · have addr : w.getReg .x20 = source t := get.current
    rw [addr,same.address,← ptr]
    exact f.current
  · exact (get.regs .x26 (by decide)).trans
      (back.twins.trans ((go.regs .x26 (by decide)).trans f.twins))

theorem AtScan.lower_frame {layer : Layer} {c : Fin (newCT (parent layer).idx)}
    (a : AtScan (.lower layer) s b y ps d (x::xs)) (f : LowerFrame layer p c s ps)
    (go : Routed (.lower layer) s u b y x ps d xs) (resume : Again h layer u t)
    (get : Reload t w) : LowerFrame layer p c w ps.tail := by
  have back := lower_back ((go.regs .x7 (by decide)).trans a.row.lazy) resume
  have same := go.same back a.row a.zone
  obtain ⟨_,carry,coords⟩ := go.lower_fields f
  have low (q : Word) (hq : q.toNat < 0x18f8) : w.getMem q = u.getMem q := by
    refine (congrFun get.mem q).trans (resume.done.frame _ ?_ ?_)
    · unfold UpperOffer.Callback.Away UpperOffer.Outside UpperOffer.Callback.Unchanged
      refine ⟨by omega,by omega,by omega,?_⟩
      rintro rfl
      exact absurd hq (by decide)
    · rintro rfl
      exact absurd hq (by decide)
  refine ⟨get.node.trans (same.node.trans f.node),fields coords low,?_,entries f.others,?_⟩
  · rw [low _ (by decide)]
    exact carry
  · exact (get.regs .x26 (by decide)).trans
      (back.twins.trans ((go.regs .x26 (by decide)).trans f.twins))

end Alias29.U2752.LogHeads.Bucket.Site
