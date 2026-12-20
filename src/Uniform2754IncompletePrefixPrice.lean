import Uniform2754IncompletePrefixSchedule
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits OrbitLimits.Suffix
namespace Stem
variable {u : Stem q} {s : Finset Spot}

def Rates (u : Stem q) (k : Fin 3) (t : ℕ) (s : Finset Spot) (p : Fin q → Spot → ℚ) :=
  ∀ i, ∀ z ∈ s, probability (fun x => u.H i x ∧ OrbitLimits.matched u.f k (t+11) u.g z x) ≤
    probability (u.H i) * p i z

theorem Rates.helpers {p : Fin q → Spot → ℚ} (rate : u.Rates k t s p)
    (a : ↥s ↪ Fin q) (w : ℚ≥0) :
    probability ((u.box a w).helpers k t) ≤
      probability (Uniform2754.HighSource.history u.H) * ∏ z, p (a z) z.val := by
  let D := OrbitLimits.Suffix.schedule a
  let fee (i : Fin q) := (D i).elim 1 (p i)
  have each (i : Fin q) :
      probability (held k u.f (t+11) u.g u.H D i) ≤ probability (u.H i) * fee i := by
    unfold OrbitLimits.Suffix.held
    cases eq : D i with
    | none => simp [fee,eq]
    | some z =>
      obtain ⟨b,_,rfl⟩ := (scheduleIff a i z).mp eq
      simpa [fee,eq] using rate i b.val b.property
  have prod : ∏ i, fee i = ∏ z, p (a z) z.val := by
    rw [←prod_subset (subset_univ (univ.map a)),prod_map]
    · apply prod_congr rfl
      intro z _
      have e : D (a z) = some z.val := (scheduleIff a _ _).mpr ⟨z,rfl,rfl⟩
      simp [fee,e]
    intro i _ miss
    have e : D i = none := by
      cases hi : D i with
      | none => rfl
      | some z =>
        obtain ⟨b,h,_⟩ := (scheduleIff a i z).mp hi
        exact (miss (mem_map.mpr ⟨b,mem_univ _,h⟩)).elim
    simp [fee,e]
  rw [Box.helpers,historyProb,historyProb,←prod,←prod_mul_distrib]
  exact prod_le_prod (fun _ _ => probNN _) (fun i _ => each i)

#print axioms Rates.helpers
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
