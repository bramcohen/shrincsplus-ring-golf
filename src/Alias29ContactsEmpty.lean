import Alias29ContactsTicket
import Alias29Marked
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8500
def vacancy (d : ℕ) (e : Atom) := d ≥ 4 ∨ e.hi ≠ e.visit ∨ (e.lo=3 ∧ e.hi=4 ∧ e.stay=0) ∨ d < e.lo ∨ e.hi < d
theorem offMark {r : Run} {d : ℕ} (v : r.valid) (h : 0 < d)
  (a : (r.atSlot d).central=false) (m : ℕ) : vacancy d (r.atom m) := by
 cases r <;> simp only [Run.valid,Run.atSlot,Run.atom,Run.streak,vacancy] at * <;>
  (try split_ifs at a ⊢) <;> simp only [Event.central,Bool.true_eq_false,and_true] at * <;> omega
theorem physicalMark {p w : Path} {s d : ℕ} {r : Run} (v : Models p w s r)
  (h : 0 < d) (off : p.site (s+d) ≠ w.site (s+d)) (m : ℕ) : vacancy d (r.atom m) := by
 by_cases z : 4 ≤ d
 · exact Or.inl z
 apply offMark v.1 h
 rw [←v.2 d (by omega)]
 exact Bool.eq_false_iff.mpr (mt (sameCenter ..).mp off)
variable {H : Type} [Fintype H] [DecidableEq H] {g : H → Stage}
namespace Frame
variable (f : Frame g) (s : ℕ) (i : f.Pick s)
omit [DecidableEq H] in
def vacant (r : H → Run) (d : ℕ) := ∀ j, vacancy d ((r j).atom 2)
omit [DecidableEq H] in
theorem markInvariant (r : Run) (d v : ℕ) :
  vacancy d (r.atom 2) ↔ markAllowed d (r.atom v)=true := by
 simp only [vacancy,markAllowed,decide_eq_true_eq]
 cases r <;> rfl
theorem sameMark (b v : ℕ) (z : f.Act → Fin (radix b)) :
  vacant (f.emit s i) = fun d => Paths.keep b (f.atoms s v) d (f.ticket s b v (i,z)) := by
 funext d
 apply propext
 constructor
 · intro m j
   rw [Paths.gate,selected]
   exact (markInvariant _ _ _).mp (m j.val)
 intro m j
 by_cases h : j ∈ f.active
 · have a := m ⟨j,h⟩
   rw [Paths.gate,selected] at a
   exact (markInvariant _ _ _).mpr a
 rw [emit,dif_neg h]
 exact Or.inr (Or.inl (by decide))
end Frame
#print axioms Frame.sameMark
end
end Short2755.Primary.RootGame.Alias29.Reentry
