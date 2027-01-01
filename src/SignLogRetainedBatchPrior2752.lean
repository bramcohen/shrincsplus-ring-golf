import SignLogRetainedBatchSlot2752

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

theorem exactHistory (tr : FixedBatch.Exact hash im b g p m n s xs t ys c) :
    History im b g p m n s xs t ys c := by
  induction tr with
  | finish pc ready fields run done => exact .finish pc ready fields run done
  | turn pc live run action _ ih => exact .turn pc live run action ih
  | insert pc live pair call a _ _ _ reply saved cost _ ih =>
    exact .insert pc live pair call a reply saved cost ih

theorem sameSlotWords (h : Bounds g p m) (lt : k < g.r+g.cap)
    (keep : ∀ x : Word, g.a ≤ x.toNat → x.toNat%8 = 0 → x.toNat+8 ≤ g.d →
      t.getMem x = s.getMem x) : SlotEq s t (w (g.a+32*k)) := by
  have := h.space
  have := h.aligned.2
  have := g.array.2
  have pos : (w (g.a+32*k)).toNat = g.a+32*k := small (by omega)
  have atWord (d : Word) (al : d.toNat%8 = 0) (le : d.toNat ≤ 24) :
      t.getMem (w (g.a+32*k)+d) = s.getMem (w (g.a+32*k)+d) := by
    apply keep <;> rw [BitVec.toNat_add_of_lt (by omega),pos] <;> omega
  exact ⟨keep _ (by omega) (by omega) (by omega),atWord 8 (by decide) (by decide),
    atWord 16 (by decide) (by decide),by rw [atWord 24 (by decide) (by decide)]⟩

theorem priorHistory (tr : FixedBatch.Exact hash im b g p m n s xs t ys c)
    (code : Matched.Blocks im b) (h : Bounds g p m) (lt : k < n) (bound : k < g.r+g.cap) :
    SlotEq s t (w (g.a+32*k)) := by
  have := g.frame.2.2
  have := g.children.2
  have := g.array.2
  induction tr with
  | finish _ _ _ _ done =>
    apply sameSlotWords h bound
    intro x low _ hi
    exact done.mem _ (by omega) (.inl hi)
  | turn pc live run act rest ih =>
    obtain ⟨_,_,turn⟩ := turn_replay code pc live run act (exactHistory rest)
    refine SlotEq.trans ?_ (ih lt)
    apply sameSlotWords h bound
    intro x low al hi
    refine mem_of_halves ⟨al,by omega⟩ ?_ ?_
    all_goals exact turn.frame _ ⟨by omega,by omega⟩ (by omega) (by omega)
  | insert _ live _ _ _ _ _ _ _ saved _ _ ih =>
    exact (oldSlot live h saved lt).trans (ih (by omega))

theorem priorBatch (code : Matched.Blocks im b) (pc : s.pc = loc b 300)
    (input : HT3.Loop.Input g p m s) (actual : FixedBatch.Actual hash im b g p m s t ys c)
    (lt : k < g.r) : SlotEq s t (w (g.a+32*k)) := by
  obtain ⟨u,_,st,tr,_⟩ := actual
  obtain ⟨v,init,_,mem,_⟩ := begin_batch code pc input
  have same : u = v := by
    have e := congrArg (evalWithAnswerFn (fun _ => 0)) ((st.execute 0).symm.trans (init.execute 0))
    rw [show Riscv.execute im 0 u = pure _ from rfl,show Riscv.execute im 0 v = pure _ from rfl,
      map_pure,map_pure] at e
    exact congrArg Execution.state e
  subst v
  have := g.frame.2.1
  have := g.frame.2.2
  have := g.children.2
  have := g.slots.2
  have := g.array.2
  refine SlotEq.trans ?_ (priorHistory tr code input.toBounds lt (by omega))
  apply sameSlotWords input.toBounds (by omega)
  intro x low _ _
  exact (congrFun mem _).trans (TopBatch.mem_other _ _ (n := g.f+44) ⟨by omega,by omega⟩ _ (by omega))

#print axioms exactHistory
#print axioms sameSlotWords
#print axioms priorHistory
#print axioms priorBatch
end Alias29.U2752.SignerLog.HT3Walk
end
