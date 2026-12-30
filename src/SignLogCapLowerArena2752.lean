import SignLogCapLowerAppendLinks2752
import SignLogCapLowerRange2752
import SignLogCapLowerAdvance2752

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.LogHeap.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall (Again parent)
open Signer.Scan.Stores.UpperOffer (Snapshot Outside)
open Signer.Scan.Stores.UpperOffer.Callback (Away Unchanged)
open LowerFrames (count)
open LogHeads.Append (Bank pointer)
open LogHeads.Scan (Held saved cur)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

structure Arena (l : Layer) (a : Account) (s : MachineState) : Prop extends Forest l a s where
  indexed : ∀ j, j = 2 ∨ j = 3 → ∃ ps ends, Resident l j (a.len j) s ps ends

variable {l : Layer} {a b : Account} {s t : MachineState} {h : Hash} {w : Word}

theorem Arena.empty (i : Indexed l s t) : Arena l Account.empty t :=
  ⟨Forest.empty l t,fun _ row => ⟨_,_,initial i row⟩⟩

theorem Arena.above (base : Arena l a s)
    (keep : ∀ x : Word, 0xc0000 ≤ x.toNat → t.getMem x = s.getMem x)
    (valid : Account.Valid l b) (same : b.len = a.len) : Arena l b t := by
  refine ⟨base.toForest.move ?_ valid same,?_⟩
  · intro j lo hi x hx
    have high : j < count l := by omega
    have ok := room_live high (base.valid.length _ lo high) hx
    apply keep
    rw [ok.middle high]
    exact (ok.bounds high).1.trans (Nat.le_add_right ..)
  · intro j row
    obtain ⟨ps,ends,bank⟩ := base.indexed j row
    rw [same]
    exact ⟨_,_,bank.above keep⟩

theorem Arena.resume (base : Arena l a s) (go : Again h l s t) : Arena l a t := by
  refine base.above ?_ base.valid rfl
  intro x high
  exact go.done.frame x (by
    unfold Away Outside Unchanged
    refine ⟨Or.inr (by omega),Or.inr (by omega),Or.inr (by omega),?_⟩
    intro eq
    rw [eq] at high
    exact absurd high (by decide)) (by
      intro eq
      rw [eq] at high
      exact absurd high (by decide))

theorem Arena.root (base : Arena l a s) (e : ExceptRoot s t) : Arena l a t := by
  refine base.above ?_ base.valid rfl
  intro x high
  apply e
  intro eq
  rw [eq] at high
  exact absurd high (by decide)

theorem Arena.changed (base : Arena l a s) (e : TopSeek.Deep.Changed s t w)
    (low : (TopSeek.stateAddr s).toNat < 0xc0000)
    (valid : Account.Valid l b) (same : b.len = a.len) : Arena l b t := by
  refine base.above ?_ valid same
  intro x high
  exact e.keep x (by intro eq; rw [eq] at high; omega)

#print axioms Arena.empty
#print axioms Arena.resume
#print axioms Arena.root
#print axioms Arena.changed
end Alias29.U2752.LogHeap.Meter
