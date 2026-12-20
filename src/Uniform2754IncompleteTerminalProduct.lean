import Uniform2754IncompleteTerminalEdge
import Uniform2754IncompleteGuardFees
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
open _root_.Uniform2754.IncompleteRows (Roots)
variable {R : Roots} {a r B : ℕ} {u s t₀ : Finset (Fin n)}

def atGuard (p : ℕ → ℚ≥0 × ℚ≥0) (B : ℕ) (bs : List Bool)
    (u t₀ : Finset (Fin n)) (e : Shape n) (i : Fin n) : ℚ :=
  if i ∈ t₀ then 1/4 else unitFee p (decide (i ∈ u)) (reframe B bs (e.2 i))

def guardRate (p : ℕ → ℚ≥0 × ℚ≥0) (B : ℕ)
    (u t₀ : Finset (Fin n)) (i : Fin n) : ℚ :=
  if i ∈ t₀ then 1 else quoteAt p (decide (i ∈ u)) (44-B)

theorem guardProduct (ok : Rates R) (ha : a ≤ 8) (lo : 36 ≤ B)
    (hr : u.Nonempty → 2 ≤ r ∧ r ≤ 28)
    (bs : List Bool) (t₀ : Finset (Fin n)) {e : Shape n} (h : e ∈ inventory 44 s) :
    ∏ i ∈ s, atGuard (rates R a r 0) B bs u t₀ e i ≤
      (GuardTile.branches s e).card * ((1:ℚ)/4)^s.card * ∏ i ∈ s, guardRate (rates R a r 0) B u t₀ i := by
  rw [GuardTile.branchCard,←prod_const (s:=s),←prod_mul_distrib,←prod_mul_distrib]
  apply prod_le_prod
  · intro i _
    unfold atGuard unitFee
    split_ifs <;> positivity
  intro i hi
  unfold atGuard guardRate
  by_cases c : i ∈ t₀
  · rw [if_pos c,if_pos c,GuardTile.choicesAt]
    split <;> norm_num
  rw [if_neg c,if_neg c]
  refine (guardFee ok ha lo (decide (i ∈ u)) (fun h => hr ⟨i,of_decide_eq_true h⟩)
    bs ((GuardTile.admissible h).2.1 i hi)).trans ?_
  exact le_of_eq (by ring)

#print axioms guardProduct
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
