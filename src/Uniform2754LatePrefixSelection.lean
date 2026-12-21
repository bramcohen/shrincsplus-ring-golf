import Uniform2754LatePrefixIdlePlan
import Uniform2754LatePrefixGap

/-! Select a plan from the action and the site of a direct helper. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix
variable {y : Fin n → Ticket} {tr : Trace n j} {t : ℕ} {s : State}
variable {μ : Fin n → ℕ} {p : ℚ} {i : Fin n}

def selection (k : Fin 3) (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j) (t : ℕ) : Plan n :=
  let a := freshAt k x y tr t
  let c := Event.turn x t
  match atTime tr t with
  | none => .idle
  | some (.inl (u,v)) => .direct (a u) u v (decide (¬central k x y u t))
  | some (.inr l) => .pair (a (l c)) (a (l (!c))) (l c) (l (!c))

theorem actual_service (h : Legal k x y tr) {v : Bool} (e : atTime tr t = some (.inl (i,v))) :
    let far := decide (¬central k x y i t)
    (Event.path k (y i)).site t = directSite (Event.path k x) t far ∧
    Event.turn (y i) t = serviceBit (Event.turn x t) v far ∧
    gap k x (y i) (t+1) = directLift (Event.turn x t) v far ∧
    (central k x y i (t+1) ↔ v = false ∧ far = false) := by
  unfold atTime at e
  split at e
  · rename_i lt
    obtain ⟨f,site,bit,lift⟩ := serves_pin _ _ _ _ (h.single ⟨t,lt⟩ i v e).2.2
    have eq : decide (¬central k x y i t) = f := by
      change (Event.path k (y i)).site t = directSite (Event.path k x) t f at site
      cases f
      · have hc : central k x y i t := site
        simp [hc]
      · have hc : ¬central k x y i t := by
          unfold central
          rw [site]
          exact (other_spec _ _).1
        simp [hc]
    dsimp only
    rw [eq]
    have small : (directLift (Event.turn x t) v f).natAbs ≤ 4 := by
      rw [direct_size]; split_ifs <;> decide
    refine ⟨site,bit,gap_eq small lift,(centered_lift small lift).trans ?_⟩
    rw [←Int.natAbs_eq_zero,direct_size]
    cases v <;> cases f <;> simp
  · contradiction

#print axioms actual_service
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
