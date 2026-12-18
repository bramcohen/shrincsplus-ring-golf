import Uniform2754ChainRepairPhysicalChartCount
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

def Chart.fee (s : ℕ) (x : Chart n) :=
  Rolling.weight x.P.b x.P.c x.P.d x.j x.r x.k *
    localFee (decide (s=32)) x.w (x.j+(x.r+x.k))

def Chart.cost (s : ℕ) (x : Chart n) :=
  x.fee s / ((perm x.sizes:ℚ) * x.w.fresh.factorial)

theorem perm_pos (xs : Sizes) : 0 < perm xs := by
  induction xs with
  | nil => exact Nat.zero_lt_one
  | cons t xs ih =>
    cases t
    exact Nat.mul_pos (Nat.factorial_pos _) ih

theorem chartMass (h : ∀ b∈U,b.available g q f s M z)
    (e : ∀ b∈U,chart g s b=x) (has : U.Nonempty)
    (T : Table) (nn : good T) :
    (∑ b∈U,b.normalized g s*T b.P) ≤ (scale (census z):ℚ) *
      (x.cost s*T x.P / (census z).a.choose x.w.fresh) := by
  have cc := chartCount h e has
  obtain ⟨b,hb⟩ := has
  have a := chartLaw (h b hb)
  rw [e b hb] at a
  have fresh := free_count (h b hb)
  rw [e b hb] at fresh
  have fee : 0≤ x.fee s := by
    refine mul_nonneg ?_ (localNN _ a.1 _)
    unfold Rolling.weight
    positivity
  have pos : 0 < (census z).a.choose x.w.fresh := Nat.choose_pos (by omega)
  have pe := perm_pos x.sizes
  have pf := Nat.factorial_pos x.w.fresh
  have item (u) (hu : u∈U) : u.normalized g s*T u.P =
      (residual (decide (s=32)) x.P x.j x.r x.k:ℚ) * x.fee s * T x.P := by
    rw [←e u hu,Chart.fee,Bin.normalized]
    simp only [chart,mul_assoc]
  rw [sum_congr rfl item,sum_const,nsmul_eq_mul,Chart.cost,div_mul_eq_mul_div,
    div_div,←mul_div_assoc]
  apply (le_div_iff₀ (by positivity)).mpr
  have t := Nat.cast_le (α:=ℚ) |>.mpr cc
  push_cast at t
  have goal := mul_le_mul_of_nonneg_right t (mul_nonneg fee (nn x.P))
  refine le_trans ?_ (goal.trans ?_) <;> exact le_of_eq (by ring)
#print axioms chartMass
end Coins.Account.Colors
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

