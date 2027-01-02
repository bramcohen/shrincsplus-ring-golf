import HeavyMeetingPadding2752
import HeavyWordTariff2752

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

open Paths Reentry.LargePort.MiddleBook
attribute [local irreducible] Finset.univ
variable {q : ℕ} (k : Fin 3) (a : Fin q → Ticket) (r : Ticket) (z : Fin 11)
open Reentry.MiddleBand
open _root_.Uniform2752.Spill (hits)

def initial := hits (fun _ => visit k (4*z.val) ((Event.path k r).site (4*z.val))) a
def incoming := hits ((physical k q).edge r z) a

theorem zero_iff (l : ↥(labels k a r z)) :
    (draw k a r z l).1 = 0 ↔ l.val ∈ initial k a r z := by
  have h := start_first (Event.tapes k a) (Event.path k r) (4*z.val) l
  simp only [initial,hits,visit,mem_filter,mem_univ,true_and]
  rw [← Nat.add_zero (4*z.val)]
  exact Iff.trans (show (draw k a r z l).1 = 0 ↔
      (draw k a r z l).1.val ≤ 0 ∧ 0 ≤ (exit (Event.tapes k a) (Event.path k r)
        l.val (4*z.val) (draw k a r z l).1).val by simp [Fin.ext_iff])
    (interval_iff _ _ _ _ _ h 0 (by decide)).symm

theorem enter_iff (l : ↥(labels k a r z)) (i : Fin 4) :
    (draw k a r z l).1 = enter i ↔ a l.val ∈ arrival k r (4*z.val+i.val) := by
  let p := Event.tapes k a
  let w := Event.path k r
  let d := (draw k a r z l).1
  have h : first p w l.val (4*z.val) d := start_first _ _ _ l
  have ad : d.val ≤ (exit p w l.val (4*z.val) d).val :=
    (exit_spec d (bits w.dir _) (bits (p.dir l.val) _)).1
  simp only [arrival,mem_filter,mem_univ,true_and,Nat.add_assoc]
  change d = i.succ ↔ p.pos l.val (4*z.val+i.val) ≠ w.site (4*z.val+i.val) ∧
    p.pos l.val (4*z.val+(i.val+1)) = w.site (4*z.val+(i.val+1))
  rw [ne_eq,interval_iff p w _ _ _ h _ (by omega),interval_iff p w _ _ _ h _ (by omega),
    Fin.ext_iff,Fin.val_succ]
  omega

#print axioms zero_iff
#print axioms enter_iff
end Meeting
end
end Uniform2752.Heavy.Middle
