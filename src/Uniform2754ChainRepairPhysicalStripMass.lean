import Uniform2754ChainRepairPhysicalAnonymous
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Coins.Account.Colors
open Rolling
variable {I : Type} [DecidableEq I] {o : I → Operation} {p a y : I → Lane}
    {last : Bool}

open Wide.Repair.Hybrid
variable {g q f : ℕ} {M : Policies} {z : Lanes n} {b c : Bin n}
variable {x : Chart n} {U : Finset (Bin n)}

def Anonymous.live (g q f s : ℕ) (M : Policies) (z : Lanes n) (y : Anonymous) :=
  ∃ x : Chart n,x.real g q f s M z ∧ anon z x=y

theorem stripMass {y : Anonymous} {V : Finset (Chart n)}
    (h : ∀ x∈V,x.real g q f s M z) (e : ∀ x∈V,anon z x=y) (has : V.Nonempty)
    (T : Table) (nn : good T) :
    (∑ x∈V,x.cost s*T x.P / (census z).a.choose x.w.fresh) ≤ y.cost s*T y.P := by
  let A := (census z).a
  let f := y.strip.w.fresh
  have bound : V.card ≤ A.choose f := by
    have eq : A=(find z .a).card := (findCard z .a).symm
    rw [eq,←card_powersetCard]
    refine card_le_card_of_injOn (Chart.new z) ?_ ?_
    · intro x hx
      unfold f
      rw [←e x hx]
      exact fresh_size (h _ hx)
    intro x hx w hw t
    exact anon_unique (h _ hx) (h _ hw) ((e x hx).trans (e w hw).symm) t
  have item (x) (hx : x∈V) : x.cost s*T x.P / (census z).a.choose x.w.fresh =
      y.cost s*T y.P / A.choose f := by
    unfold f
    rw [←e x hx]
    rfl
  have pos : (0:ℚ)< A.choose f := Nat.cast_pos.mpr (lt_of_lt_of_le (card_pos.mpr has) bound)
  obtain ⟨x,hx⟩ := has
  have fee : 0 ≤ y.cost s := by rw [←e x hx];exact anon_nn (h x hx)
  rw [sum_congr rfl item,sum_const,nsmul_eq_mul,←mul_div_assoc]
  apply (div_le_iff₀ pos).mpr
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr bound) (mul_nonneg fee (nn _))
#print axioms stripMass
end Coins.Account.Colors
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

