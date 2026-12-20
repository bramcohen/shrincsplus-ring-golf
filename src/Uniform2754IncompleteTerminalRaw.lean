import Uniform2754IncompleteTerminalFold
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace Terminal
open _root_.Uniform2754.IncompleteRows (Row Roots lowerNode upperNode Route)
variable {B : ℕ} {k : Fin 3}

def directCost (A : Row t) (B r h e : ℕ) : ℚ≥0 :=
  (r.factorial:ℚ≥0) * (h-r).factorial / 2^(11*h) *
    endAtCut B A.rho (rates A.roots (t+22-B) r e) ⟨0,h,r⟩

theorem atNode (A : Row t) (r h e : ℕ) (branch : B = 36 ∨ B = 40) (nz : e ≠ 0) :
    directCost A B r h e = endpoint A B r e h := by
  have b : B ≠ 28 := by omega
  have c : B ≠ 32 := by omega
  have d : B ≠ 44 := by omega
  simp only [directCost,show rates A.roots (t+22-B) r e = _root_.Uniform2754.IncompleteRows.price A.roots (t+22-B) e by funext i; simp [rates,nz],endpoint,component,if_neg b,if_neg c,
    _root_.Uniform2754.IncompleteRows.byEnd,if_neg d]
  rfl

def Raw (A : Row t) (k : Fin 3) (n B : ℕ) :=
  ∀ u : Finset (Fin n), u.card ≠ 1 → ∀ s ∈ eligible u,
    assigned A.roots k B (t+11) u s ≤ directCost A B u.card s.card 0

theorem fixedOfRaw (A : Row t) (branch : B = 36 ∨ B = 40)
    (route : Route.allowed t (.cut B)) (hi : n ≤ 28) (checked : Rates A.roots)
    (paid : Raw A k n B) : FixedSets A k n B := by
  intro u ne s hs
  have little : u.card ≤ 28 := (show u.card ≤ n by simpa using card_le_univ u).trans hi
  have lim : t+22-B ≤ 8 := by have := route.2.2.1;omega
  have rel : Curve u.card (directCost A B u.card s.card) :=
    (Curve.const _ _).mul ((priced A.roots _ lim checked ne little).fold B A.rho ⟨0,s.card,u.card⟩)
  have v := paid u ne s hs
  by_cases z : u.card = 0
  · simp only [Curve,if_pos z,atNode A _ _ _ branch (by decide : (4:ℕ) ≠ 0)] at rel
    simpa only [if_pos z] using v.trans rel
  have l : lowerNode u.card ≠ 0 := by unfold lowerNode; split_ifs <;> decide
  have b : upperNode u.card ≠ 0 := by unfold upperNode; split_ifs <;> decide
  simp only [Curve,if_neg z,atNode A _ _ _ branch l,atNode A _ _ _ branch b] at rel
  simp only [if_neg z]
  exact (pow_le_pow_left₀ (by positivity) v _).trans rel

#print axioms fixedOfRaw
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
