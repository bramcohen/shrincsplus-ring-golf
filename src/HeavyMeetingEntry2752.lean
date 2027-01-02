import HeavyMeetingAccept2752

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
open WordTariff
variable (j : ℕ)

theorem counts (ok : allowed (physical k q) a r) :
    (physicalPath k a r j z).fromState.1.val = number k a r z.val ∧
    (physicalPath k a r j z).toState.1.val = number k a r (z.val+1) ∧
    (physicalPath k a r j z).count.val = arrived k a r z :=
  ⟨Nat.mod_eq_of_lt (number_bound k a r ok z.val (by omega)),
   Nat.mod_eq_of_lt (number_bound k a r ok (z.val+1) (by omega)),
   Nat.mod_eq_of_lt (arrived_bound k a r ok z)⟩

theorem entry_legal (ok : allowed (physical k q) a r) (v : Data)
    {f : Option (Fin 4)} {F : Finset (Fin q)} (h : Forced k a r z f F) :
    let l := physicalPath k a r j z
    Words.legal (inputs v k z) l.fromState.1.val l.toState.1.val l.count.val f := by
  obtain ⟨c,d,m⟩ := counts k a r z j ok
  dsimp only
  rw [c,d,m]
  exact Forced.legal k a r z f F h v

theorem physical_gate (ok : allowed (physical k q) a r) (v : Data)
    {f : Option (Fin 4)} {F : Finset (Fin q)} (h : Forced k a r z f F)
    (g : blocked k a r j) :
    let l := physicalPath k a r j z
    Words.legal (inputs v k z) l.fromState.1.val l.toState.1.val l.count.val f ∧
    accepts j z l (actual k a r z) :=
  ⟨entry_legal k a r z j ok v h,accepts_actual k a r z j g⟩

#print axioms counts
#print axioms entry_legal
#print axioms physical_gate
end Meeting
end
end Uniform2752.Heavy.Middle
