import HeavyStagePeak2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace Compact

def cell (i t : State) (m : Fin 15) : Entry := ⟨i,t,m⟩

def entrySum (k : Fin 3) (z : Fin 11) (e : ℕ) (w : Entry → ℚ) (i t : State) :=
  ∑ m : Fin 15, if test k z (cell i t m) ≤ e then w (cell i t m) else 0

theorem contract (k : Fin 3) (z : Fin 11) (e : ℕ) (w : Entry → ℚ) (i t : State) :
    (∑ l ∈ univ.filter (fun l => test k z l ≤ e),
      if i = l.fromState ∧ t = l.toState then w l else 0) = entrySum k z e w i t := by
  have inj : Function.Injective (cell i t) := fun _ _ h => congrArg Entry.count h
  have mem (l : Entry) (h : i = l.fromState ∧ t = l.toState) : l ∈ univ.image (cell i t) :=
    mem_image.mpr ⟨l.count,mem_univ _,by rw [h.1,h.2]; rfl⟩
  rw [sum_filter]
  refine (sum_subset (subset_univ (univ.image (cell i t))) ?_).symm.trans ?_
  · intro l _ hn
    rw [if_neg (mt (mem l) hn),ite_self]
  rw [sum_image inj.injOn]
  simp [entrySum,cell]

def preBlock (p : Rates) (k : Fin 3) (z : Fin 11) (e : ℕ) : Block State :=
  ⟨entrySum k z e (p.plain z),entrySum k z e (p.change z)⟩

def block (p : Rates) (k : Fin 3) (j : ℕ) (z : Fin 11) (e : ℕ) : Block State :=
  if z.val = (j+1)/4 then withNormal p.normal (preBlock p k z e) else preBlock p k z e

end Compact

#print axioms Compact.contract
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
