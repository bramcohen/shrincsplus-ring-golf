import HeavyLogPhysical2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff.Histories
open Words
attribute [local irreducible] Finset.univ
set_option maxRecDepth 16000

namespace Target.Owners
open GuardPower.Exchange PhysicalRanks
variable {q : ℕ} (k : Fin 3)

namespace Visits
open Donor

variable {n : ℕ} {X : Type} [Fintype X] [DecidableEq X] {E : X → X → Prop}
  {b : X → ℚ} {e : X → X → ℚ} {R A : Finset X} {F : Finset (Fin n → Fin q)}
  (u : Log.Budget E b e R A F) (f : Fin n → Fin q) (i : Fin q)
  (tested : Bool) (W : Finset (Tape k)) (a : Tape k) (release : Fin n → ℕ)
variable (S : Finset (Fin q))

theorem increasing {m : ℕ} (j : Fin m → Fin n) (h : StrictMono j) :
    (List.ofFn j).Pairwise (· < ·) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ,List.pairwise_cons]
    constructor
    · intro w hw
      obtain ⟨b,rfl⟩ := List.mem_ofFn.mp hw
      exact h (Fin.succ_pos b)
    exact ih _ (fun _ _ lt => h (Fin.succ_lt_succ_iff.mpr lt))

theorem sorted : (order f i).Pairwise (· < ·) :=
  (increasing id (fun _ _ lt => lt)).filter _

theorem member (w : Fin n) : w ∈ order f i ↔ f w = i := by
  rw [order,List.mem_filter,decide_eq_true_eq]
  exact ⟨fun h => h.2.symm,fun h => ⟨List.mem_ofFn.mpr ⟨w,rfl⟩,h.symm⟩⟩

def First (w : Fin n) := f w = i ∧ ∀ b < w, f b ≠ i
def Next (v w : Fin n) := f v = i ∧ f w = i ∧ v < w ∧ ∀ b, v < b → b < w → f b ≠ i

theorem remove (P : Fin n → Prop) (v : Fin n) (ws : List (Fin n))
    (ord : (v :: ws).Pairwise (· < ·))
    (all : ∀ w, w ∈ v :: ws ↔ P w) :
    P v ∧ (∀ b < v, ¬ P b) ∧ ∀ b, b ∈ ws ↔ v < b ∧ P b := by
  have lt := (List.pairwise_cons.mp ord).1
  refine ⟨(all v).mp List.mem_cons_self,?_,?_⟩
  · intro b hb yes
    rcases List.mem_cons.mp ((all b).mpr yes) with rfl|h
    · exact lt_irrefl _ hb
    exact lt_asymm hb (lt b h)
  intro b
  refine ⟨fun h => ⟨lt b h,(all b).mp (List.mem_cons_of_mem _ h)⟩,?_⟩
  rintro ⟨l,p⟩
  exact (List.mem_cons.mp ((all b).mpr p)).resolve_left (ne_of_gt l)
end Visits

end Target.Owners
#print axioms Target.Owners.Visits.increasing
#print axioms Target.Owners.Visits.sorted
#print axioms Target.Owners.Visits.member
#print axioms Target.Owners.Visits.remove
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
