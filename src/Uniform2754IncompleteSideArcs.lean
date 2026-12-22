import Uniform2754IncompleteSideBound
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

open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.Layout

namespace Backward
variable (D : Cover.Band Spot) (tiles : Finset Spot) (g stop : ℤ)
  (p : Spot → ℚ) (scale : ℕ) (arc : ℤ → Spot → ℕ)

def outgoing (r : ℤ) :=
  tiles.filter fun z => (D.side stop).reaches g r z

def units (r a : ℤ) : ℕ :=
  if r = stop then scale else
    ∑ z ∈ (outgoing D tiles g stop r).filter (fun z => a ≤ D.left z), arc r z

def balance (r a : ℤ) : ℚ :=
  (units D tiles g stop scale arc r a : ℚ) / scale

structure Arcs : Prop where
  positive : 0 < scale
  price : ∀ z ∈ tiles, 0 ≤ p z
  covers : ∀ r, 0 ≤ r → r < stop → ∀ z ∈ outgoing D tiles g stop r,
    p z * (units D tiles g stop scale arc (D.right z) (r+g+1) : ℚ) ≤ arc r z

theorem splitUnits (r a : ℤ) (lt : r < stop) (lim : a ≤ r+g) :
    units D tiles g stop scale arc r a =
      (∑ z ∈ tiles.filter (fun z => D.allowed z ∧ r < D.right z ∧ D.right z ≤ stop ∧
        D.left z = a), arc r z) + units D tiles g stop scale arc r (a+1) := by
  simp only [units,if_neg (ne_of_lt lt)]
  rw [←sum_filter_add_sum_filter_not _ (fun z => D.left z = a)]
  congr 1
  · refine sum_congr ?_ (fun _ _ => rfl)
    ext z
    simp only [outgoing,mem_filter,Cover.Band.reaches,Cover.Band.side]
    grind
  refine sum_congr ?_ (fun _ _ => rfl)
  ext z
  simp only [mem_filter]
  grind

theorem arcTable (A : Arcs D tiles g stop p scale arc) :
    Table D tiles g stop p (balance D tiles g stop scale arc) := by
  have pos : (0:ℚ) < scale := by exact_mod_cast A.positive
  refine ⟨A.price,?_,?_,?_⟩
  · intros
    unfold balance
    positivity
  · intro a _
    simp [balance,units,div_self pos.ne']
  intro r a lo lt _ lim
  unfold balance
  rw [splitUnits D tiles g stop scale arc r a lt lim, Nat.cast_add, add_div, Nat.cast_sum,
    sum_div]
  refine add_le_add (sum_le_sum fun z hz => ?_) le_rfl
  obtain ⟨mem,allowed,adv,cap,left⟩ := mem_filter.mp hz
  have out : z ∈ outgoing D tiles g stop r :=
    mem_filter.mpr ⟨mem,⟨allowed,cap⟩,left.le.trans lim,adv⟩
  rw [←mul_div_assoc]
  exact div_le_div_of_nonneg_right (A.covers r lo lt z out) pos.le

#print axioms arcTable
end Backward
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
