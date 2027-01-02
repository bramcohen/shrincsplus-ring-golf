import HeavyMeetingStep2752
import HeavyMeetingExit2752

namespace Uniform2752.Heavy.Middle
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace Meeting
open Read Words

open _root_.Short2755.Primary.RootGame.Alias29
open Contacts
open _root_.Alias29.Digest (Ticket)
set_option maxRecDepth 14000

variable {H : Type} (p : Tapes H) (w : Path) (l : H) (s : ℕ) (a : Fin 5)

def first :=
  p.pos l (s+a.val) = w.site (s+a.val) ∧ ∀ i < a.val, p.pos l (s+i) ≠ w.site (s+i)

def bits (f : ℕ → Bool) (s : ℕ) : Word := fun i => f (s+i.val)

def exit := exitAt a (bits w.dir s) (bits (p.dir l) s)

theorem directions (i : Fin 4) (lo : a.val ≤ i.val) (hi : i.val ≤ (exit p w l s a).val) :
    p.dir l (s+i.val) = w.dir (s+i.val) ↔ i.val < (exit p w l s a).val :=
  (exit_spec a (bits w.dir s) (bits (p.dir l) s)).2 i lo hi

theorem interval_iff (h : first p w l s a) (i : ℕ) (hi : i ≤ 4) :
    p.pos l (s+i) = w.site (s+i) ↔ a.val ≤ i ∧ i ≤ (exit p w l s a).val := by
  have ad : a.val ≤ (exit p w l s a).val :=
    (exit_spec a (bits w.dir s) (bits (p.dir l) s)).1
  induction i with
  | zero =>
    by_cases e : a.val = 0
    · simpa [e] using h.1
    exact iff_of_false (h.2 0 (by omega)) (fun z => by omega)
  | succ i ih =>
    rcases lt_trichotomy (i+1) a.val with lt|eq|gt
    · exact iff_of_false (h.2 _ lt) (fun z => by omega)
    · rw [eq]
      exact iff_of_true h.1 ⟨le_rfl,ad⟩
    have lo : a.val ≤ i := by omega
    have recu := next_iff p w l (t:=s+i) h.1 (by omega) (by omega)
    rw [← Nat.add_assoc,recu,ih (by omega)]
    by_cases up : i ≤ (exit p w l s a).val
    · have dir : p.dir l (s+i) = w.dir (s+i) ↔ i < (exit p w l s a).val := directions p w l s a ⟨i,by omega⟩ lo up
      rw [dir]
      omega
    omega

#print axioms directions
#print axioms interval_iff
end Meeting
end
end Uniform2752.Heavy.Middle
