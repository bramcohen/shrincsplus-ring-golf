import Uniform2753FiniteOpen

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace SheetMass

open GapEdges

open LateCount LateCount.Full Paired Return.OrbitBill
variable {j : ℕ} {A : Ticket → Bucket n → Prop}

open Forest Forest.Walk

variable {g : ℕ} {y : ℤ} {p : ℚ}

open Arrival
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Census

set_option maxHeartbeats 2800000
set_option maxRecDepth 10000

def fullEnvelope (j : ℕ) (M : PooledRows.Cell → ℕ → ℚ) (t : ℕ) :=
  ∑ c ∈ PooledRows.upperCells, openWeight j c * confined (c.2.val+1) (M c) t

/-- Charge every eligible subset to the same 29 nonnegative columns.
    Only the short binomial test depends on the gap. -/
theorem singleEnvelope (j : ℕ) (M : PooledRows.Cell → ℕ → ℚ)
    (cover : ∀ c ∈ PooledRows.upperCells, ∀ g ∈ Icc 1 28, MomentCover c j g (M c))
    (E : ℕ → ℚ) (top : ∀ t ≤ 28, fullEnvelope j M t ≤ E t)
    (C : ℕ → ℚ) (nn : ∀ g ∈ Icc 1 28, 0 ≤ C g)
    (price : ∀ g ∈ Icc 1 28, ∀ d ≤ 28, gapShifted g d (confined 28 E) * 134^d ≤ C g) :
    ∀ g ∈ Icc 1 28, Covered j g (C g) := by
  intro g hg
  have sub : PooledRows.eligible g ⊆ PooledRows.upperCells := filter_subset _ _
  refine finiteOpen j g M (fun c hc => cover c (sub hc) g hg) E ?_ (nn g hg) (price g hg)
  intro t ht
  refine le_trans (sum_le_sum_of_subset_of_nonneg sub ?_) (top t ht)
  intro c hc _
  obtain ⟨_,_,_,_,_,_,_,pos,_⟩ := cover c hc g hg
  refine mul_nonneg ?_ ?_
  · unfold openWeight Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.scale
      Load.commonPrice Load.common leafFactor
    positivity
  unfold confined
  split
  · exact pos _ (by assumption)
  exact le_rfl

def simplePrice (A : ℚ) (g : ℕ) := A * ((4/134:ℚ)+1)^(3*g+2) / 5^(g+1)

theorem simpleBound (A : ℚ) (nn : 0 ≤ A) (g d : ℕ) :
    gapShifted g d (confined 28 (fun t => A / 134^t)) * 134^d ≤ simplePrice A g := by
  unfold gapShifted simplePrice Tilt.binomial
  rw [div_mul_eq_mul_div,add_pow,sum_mul,mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun r _ => ?_) (by positivity)
  dsimp only
  unfold confined
  split
  · dsimp only
    rw [one_pow,div_pow,pow_add]
    apply le_of_eq
    field_simp
  · simp only [mul_zero,zero_mul]
    positivity

theorem geometricOpen (j : ℕ) (M : PooledRows.Cell → ℕ → ℚ)
    (cover : ∀ c ∈ PooledRows.upperCells, ∀ g ∈ Icc 1 28, MomentCover c j g (M c))
    (A : ℚ) (nn : 0 ≤ A)
    (upper : ∀ d ≤ 28, fullEnvelope j M d * 134^d ≤ A) :
    ∀ g ∈ Icc 1 28, Covered j g (simplePrice A g) :=
  singleEnvelope j M cover (fun t => A / 134^t)
    (fun t ht => (le_div_iff₀ (by positivity : (0:ℚ) < 134^t)).mpr (upper t ht))
    (simplePrice A) (fun g _ => by unfold simplePrice; positivity)
    (fun g _ d _ => simpleBound A nn g d)

end SheetMass
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
