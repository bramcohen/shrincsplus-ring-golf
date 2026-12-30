import HeavyMeetingSplit2752
import HeavyWordFront2752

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
variable (f : Option (Fin 4)) (F : Finset (Fin q))

structure Forced : Prop where
  size : F.card = compulsory f
  at_turn : ∀ l ∈ F, a l ∈ arrival k r (4*z.val+(f.getD 0).val)

theorem no_force : Forced k a r z none ∅ := by
  constructor <;> simp [compulsory]

theorem one_force (i : Fin 4) (l : Fin q) (h : a l ∈ arrival k r (4*z.val+i.val)) :
    Forced k a r z (some i) {l} := by
  constructor
  · simp [compulsory]
  intro x hx
  rw [mem_singleton.mp hx]
  exact h

theorem Forced.sub (h : Forced k a r z f F) : F ⊆ incoming k a r z :=
  fun l hl => (incoming_iff k a r z l).mpr ⟨f.getD 0,h.at_turn l hl⟩

theorem supported (i : Fin 4) (x : Ticket) (h : x ∈ arrival k r (4*z.val+i.val)) :
    i ∈ WordTariff.support k z := by
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  unfold WordTariff.time
  by_contra hn
  rw [arrival_empty k r _ (by omega)] at h
  exact notMem_empty _ h

theorem outgoing_le : number k a r (z.val+1) ≤ number k a r z.val + arrived k a r z := by
  rw [← label_count,← end_count]
  apply le_trans (sum_le_sum (g:=fun _ => (1 : ℕ)) (fun _ _ => by split <;> omega))
  simp

#print axioms no_force
#print axioms one_force
#print axioms Forced.sub
#print axioms supported
#print axioms outgoing_le
end Meeting
end
end Uniform2752.Heavy.Middle
