import SignOwnerOfferRoute

/-! Bound the owner traversal by the actual remaining offer counter.
Search between offers pays separately for menu and combine operations.
Only a callback that leaves positive credit can re-enter the search. -/
namespace Alias29.U2752.Signer.Scan.VisitData.OwnerLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark Place)
open Alias29.Contest Alias29.SignRetry
open PaidSign (Piece)
open Stores Stores.OwnerOffer
open Attached hiding count
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1900000
attribute [local irreducible] SaltWire.index SaltWire.hide RingRows.price

variable {s t u entry tree old decoded : MachineState} {q : Hash}
  {p : Place} {mark : Mark} {n b budget : Nat} {h : Tree} {st : St}
  {I : MachineState → Nat → Prop}

def slots (s : MachineState) := (count s).toNat

structure Context (entry tree : MachineState) (mark : Mark) (old decoded : MachineState)
    (p : Place) (n b : Nat) (s : MachineState) : Prop
    extends Route.Saved region old decoded p n b s where
  data : Data entry tree s mark
  control : Route.Control p s

theorem initial {w v : MachineState} (start : Route.First region old decoded p n b q w v s)
    (data : Data entry tree s mark) : Context entry tree mark old decoded p n b s :=
  ⟨start.toSaved,data,start.control⟩

structure Transfer (s t : MachineState) : Prop where
  base : t.getReg .x2 = s.getReg .x2
  ctrl : t.getReg .x3 = s.getReg .x3
  link : t.getMem 0x100000 = s.getMem 0x100000
  credits : t.getMem 0x100010 = s.getMem 0x100010
  frame : Route.Frame region s t

theorem Transfer.slots (tr : Transfer s t) : OwnerLoop.slots t = OwnerLoop.slots s := by
  change (extractWord32 (t.getMem 0x100010) 0).toNat =
    (extractWord32 (s.getMem 0x100010) 0).toNat
  rw [tr.credits]

theorem miss_pc (caller : h.link = (Route.height p).link) : h.pc 55 = (Route.height p).miss := by
  generalize Route.height p = l at caller ⊢
  cases h <;> cases l <;> first | rfl | exact absurd caller (by decide)

/-- The invariant I can record a resumed right scan, a fresh tree search
or a pending first-pass offer. Its budget excludes the offers themselves. -/
structure Frontier (q : Hash) (h : Tree) (I : MachineState → Nat → Prop)
    (s t : MachineState) (left : Nat) : Prop extends Transfer s t where
  site : t.pc = h.pc 55 ∨ t.pc = h.base
  valid : t.pc = h.base → count t ≠ 0 → Pair (regs t)
  more : t.pc = h.base → count t ≠ 0 → ∀ u, Callback.Done h t u (q (query t)) →
    Callback.Resume h t u → I u left

def Search (q : Hash) (h : Tree) (I : MachineState → Nat → Prop)
    (entry tree : MachineState) (mark : Mark)
    (old decoded : MachineState) (p : Place) (n b : Nat) :=
  ∀ s budget, I s budget → Context entry tree mark old decoded p n b s →
    ∃ work, work ≤ budget ∧ Piece image q
      (fun t => ∃ left, work + left ≤ budget ∧ Frontier q h I s t left) s work

/-- The terminal successful callback retains the actual reply and
child pointers at the result test. A retry exposes the fresh scan. -/
def End (entry tree : MachineState) (mark : Mark) (old decoded : MachineState)
    (p : Place) (n b : Nat) (h : Tree) (q : Hash) (st : St) (u : MachineState) :=
  Route.OwnerRetry entry q mark (memory entry mark) n b st p u ∨
  ∃ t, Issued entry tree mark old decoded p n b h q t u ∧
    Callback.status t (q (query t)) = 1 ∧ ¬ Callback.Veto t ∧
    Callback.Back h u 1 ∧ Children t (regs t) u

private theorem add_room {post : MachineState → Prop} {i j : Nat}
    (run : Piece image q post s i) (fits : i ≤ j) : Piece image q post s j := by
  obtain ⟨_,next⟩ := run
  exact ⟨_,next.weaken fits le_rfl⟩

private theorem fee_le (t : MachineState) : offerFee t ≤ slots t := by
  unfold slots offerFee
  split
  · exact Nat.zero_le _
  · next nz => exact Nat.pos_of_ne_zero (fun e => nz (BitVec.eq_of_toNat_eq e))

theorem loop {s : MachineState} {budget : Nat} (live : Live entry q mark (inv entry q mark) (n+1) (b+1) st old)
    (caller : h.link = (Route.height p).link)
    (step : Search q h I entry tree mark old decoded p n b)
    (start : I s budget) (ctx : Context entry tree mark old decoded p n b s) :
    Piece image q (End entry tree mark old decoded p n b h q st) s (budget + slots s) := by
  obtain ⟨work,fits,run⟩ := step s budget start ctx
  rw [show budget + slots s = work + (budget - work + slots s) by omega]
  refine run.bind ?_
  rintro t ⟨left,available,front⟩
  have credit := front.toTransfer.slots
  have same := front.frame.for_retry (b := b) front.base
  rcases front.site with miss|pc
  · have site := ctx.control.miss (miss.trans (miss_pc caller)) front.ctrl front.link
    have retry := ctx.toSaved.owner_failed live (supported _ _) same site
    refine add_room (i := 0) ?_ (Nat.zero_le _)
    exact retry.bind (c := 0) (fun _ ok => ⟨0,.next (.inl ok)⟩)
  have r := offer_ready ctx.toSaved ctx.control ctx.data pc caller front.base front.ctrl
    front.link front.frame
  have paid := r.dispatch live (front.valid pc)
  have bound := fee_le t
  rw [show budget - work + slots s =
    offerFee t + (budget - work + slots s - offerFee t) by omega]
  refine paid.bind ?_
  intro u out
  cases out with
  | retry _ _ next =>
    exact add_room ⟨0,.next (.inl next)⟩ (Nat.zero_le _)
  | select i yes ok back children =>
    exact add_room ⟨0,.next (.inr ⟨t,i,yes,ok,back,children⟩)⟩ (Nat.zero_le _)
  | resume i _ _ go =>
    have decrease : slots u + 1 = slots t := i.fewer
    have debit : offerFee t = 1 := by unfold offerFee; rw [if_neg i.more]
    have smaller : slots u < slots s := by omega
    have resume := front.more pc i.more u i.done go
    exact add_room (loop live caller step resume ⟨i.toSaved,i.data,i.control go⟩) (by omega)
termination_by slots s
decreasing_by exact smaller

end Alias29.U2752.Signer.Scan.VisitData.OwnerLoop
