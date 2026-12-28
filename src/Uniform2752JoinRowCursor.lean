import Uniform2752JoinRowMove

/-! Bound the physical partner suffix by the number of draws.
A stored cursor can point one past the final available partner. -/

namespace Alias29.U2752.JoinSweep.Physical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (base addr lists count count_le list_span capacity modulus Fields)
open TopBatch (w read small)
open Uniform2752.JoinHeap Uniform2752.JoinProducer
open Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip (layer)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 19000


variable {l : Layer} {s t : MachineState} {j i n : Nat}


open Uniform2752.JoinPartner (width)

def parked (l : Layer) (s : MachineState) (j : Nat) :=
  cursorAt s j ≠ 0 →
    ∃ k, k ≤ (stepAt s j+1)/2 ∧
      cursorAt s j = (if stepAt s j % 2 = 0 then start l (2*j+1) else start l (2*j))+32*k

structure Cursors (l : Layer) (s : MachineState) : Prop where
  seen : Covered s l
  saved : ∀ j, 1 ≤ j → 2*j+1 < count l → parked l s j

theorem Cursors.initial (ready : LowerFrames.Ready l s t) : Cursors l t := by
  refine ⟨initial_covered ready,?_⟩
  intro i lo hi ne
  exact False.elim (ne (empty_list (ready.read i lo (by omega)) (by omega)).cur)

theorem Cursors.retry (c : Cursors l s) (back : Restored s t) : Cursors l t := by
  refine ⟨back.covered c.seen,?_⟩
  intro i lo hi
  obtain ⟨step,cur⟩ := back.cursor (a := l) (j := i) (by omega)
  rw [parked,step,cur]
  exact c.saved i lo hi

theorem Cursors.range (c : Cursors l s) (lo : 1 ≤ j) (hi : 2*j+1 < count l)
    (active : cursorAt s j ≠ 0) :
    ∃ k n, cursorAt s j = (if stepAt s j%2 = 0 then start l (2*j+1) else start l (2*j))+32*k ∧
      k+n = width (delivered s l (2*j)) (delivered s l (2*j+1)) (stepAt s j) := by
  have both := c.seen j lo hi
  rw [drawsAt,if_neg active] at both
  obtain ⟨left,right⟩ := both
  obtain ⟨k,le,eq⟩ := c.saved j lo hi active
  have len : width (delivered s l (2*j)) (delivered s l (2*j+1)) (stepAt s j) =
      (stepAt s j+1)/2 := by
    unfold width
    split_ifs <;> omega
  exact ⟨k,(stepAt s j+1)/2-k,eq,by omega⟩

theorem Cursors.change (c : Cursors l s) (hi : i < count l)
    (patch : Patch l i s t)
    (grows : ∀ j, 2 ≤ j → j < count l → delivered s l j ≤ delivered t l j)
    (active : 2*i+1 < count l → Seen s l i (drawsAt t i) ∧ parked l t i) :
    Cursors l t := by
  constructor
  · intro j lo bound
    have old : Seen s l j (drawsAt t j) := by
      by_cases eq : i = j
      · subst j;exact (active bound).1
      rw [patch.draws hi (by omega) eq]
      exact c.seen j lo bound
    exact ⟨old.1.trans (grows _ (by omega) (by omega)),old.2.trans (grows _ (by omega) bound)⟩
  · intro j lo bound
    by_cases eq : i = j
    · subst j;exact (active bound).2
    have := count_le l
    have same := patch.frames hi (by omega : j < count l) eq
    rw [parked,stepAt,cursorAt,
      same (base j+24) (by omega) (by omega) ⟨by unfold base;omega,by unfold base;omega⟩,
      same (base j+28) (by omega) (by omega) ⟨by unfold base;omega,by unfold base;omega⟩]
    exact c.saved j lo bound

#print axioms Cursors.range
#print axioms Cursors.change
end
end Alias29.U2752.JoinSweep.Physical
