import SignLogRetainedBatchPrior2752

/-! See SignLogRetainedBatchSlots2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.HT3Walk
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open Alias29.U2752.HT3
open Alias29.U2752.HT3.Loop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (Items read Valid w small)
open TopCombine (loc)
open TopHash (start slot)
open Uniform2752.JoinLabel
open Signer.Scan.Attached.Route.LowerCall.Batch (mem_of_halves)
variable {im : Image} {b : Word} {s t u v : MachineState} {g : HT3.Loop.Layout}
variable {p m n i j k : Nat} {xs ys : Items} {c : ExecCost} {a : BitVec 256} {hash : Hash}

structure IssuedAt (hash : Hash) (g : HT3.Loop.Layout) (m k : Nat)
    (v t : MachineState) : Prop where
  site : slot v = w (g.a+32*k)
  frame : v.getReg .x4 = w g.f
  ready : TopHash.PairReady v
  modulus : TopHash.modulus v = divisor m
  same : SameLabels v
  kept : Keep g v t
  tree : t.getMem 0x2008 = v.getMem 0x2008
  record : Matched.Record v t (hash (TopHash.packet (TopHash.pairWords v))) m

theorem freshHistory (tr : FixedBatch.Exact hash im b g p m n s xs t ys c)
    (code : Matched.Blocks im b) (h : Bounds g p m) (lo : n ≤ k) (lt : k < n+c.blocks) :
    ∃ v, IssuedAt hash g m k v t := by
  induction tr with
  | finish _ _ _ _ _ =>
    simp only [Nat.add_zero] at lt
    omega
  | turn _ _ _ _ _ ih =>
    simp only [ExecCost.add,Nat.zero_add] at lt
    exact ih lo lt
  | @insert n i j z s u t xs ys c pc live pair call a actual tags kept reply saved cost rest ih =>
    simp only [ExecCost.add,Nat.zero_add] at lt
    rcases lo.eq_or_lt with eq|greater
    · subst k
      obtain ⟨table,pos,_⟩ := live.table h
      have full := History.insert pc live pair call a reply saved cost (exactHistory rest)
      refine ⟨s,pos,live.cur.ready.ctl.frame,pair,table.modEq,tags,kept,full.tree code h,?_⟩
      have same : SlotEq u t (slot s) := by
        rw [pos]
        have := live.cur.room
        have := live.limit
        exact priorHistory rest code h (by omega) (by omega)
      rw [← actual]
      exact same.record (saved.fields table (slotBefore live h)).1
    · exact ih (by omega) (by omega)

theorem freshBatch (code : Matched.Blocks im b) (input : HT3.Loop.Input g p m s)
    (actual : FixedBatch.Actual hash im b g p m s t ys c)
    (lo : g.r ≤ k) (lt : k < g.r+c.blocks) : ∃ v, IssuedAt hash g m k v t := by
  obtain ⟨u,d,_,tr,rfl⟩ := actual
  simp only [ExecCost.add,Nat.zero_add] at lt
  exact freshHistory tr code input.toBounds lo lt

#print axioms freshHistory
#print axioms freshBatch
end Alias29.U2752.SignerLog.HT3Walk
end
