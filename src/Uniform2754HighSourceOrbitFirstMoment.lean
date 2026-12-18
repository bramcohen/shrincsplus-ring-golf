import Uniform2754HighSourceOrbitFirstAll
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 20000
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
def tilt : ℚ := 5/4
def bump (i : ℕ) := tilt^(2^(4-i):ℕ) - 1
theorem tiltLo : 1 ≤ tilt := by norm_num [tilt]
theorem bumpLo (i : ℕ) : 0 ≤ bump i := sub_nonneg.mpr (one_le_pow₀ tiltLo)

variable (k : Fin 3)
def touched (f : FrameOf) (k : Fin 3) (t i : ℕ) (x : ℤ) (r : Ticket) :=
    f.atSite i ((Event.path k r).site (t+i)) (1024+x)

theorem atMostOne (i : ℕ) (x : ℤ) (l : 11 ≤ t+i) (u : t+i ≤ 44) :
    avg (fun r => Masks.ind (touched f k t i x r)) ≤ 1/2048 := by
  by_cases has : ∃ r, touched f k t i x r
  · obtain ⟨r,v⟩ := has
    refine le_trans (avgMono ?_) (pointAt k _ l u ((Event.path k r).site (t+i)))
    intro y
    by_cases a : touched f k t i x y
    · have e := FrameOf.siteUnique (show f.atSite i _ _ from a) v
      simp [Masks.ind,a,e]
    unfold Masks.ind
    rw [if_neg a]
    split <;> norm_num
  have none : ∀ y, ¬ touched f k t i x y := not_exists.mp has
  simp [Masks.ind,none,avgConst]

def activeCost (f : FrameOf) (k : Fin 3) (t i : ℕ) (x : ℤ) (r : Ticket) :=
    bump i * Masks.ind (touched f k t i x r)
def bar (i : ℕ) := Icc (0:ℤ) (64*size i)
def axis (f : FrameOf) (k : Fin 3) (t : ℕ) (r : Ticket) :=
  1 + ∑ i∈range 4, ∑ x∈bar i, activeCost f k t i x r

theorem activeLo (i : ℕ) (x : ℤ) (r : Ticket) : 0 ≤ activeCost f k t i x r := by
  unfold activeCost Masks.ind
  split <;> simp [bumpLo]
theorem axisLo (r : Ticket) : 1 ≤ axis f k t r := by
  apply le_add_of_nonneg_right
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => activeLo _ _ _ _

theorem averageSum {X : Type} (s : Finset X) (c : X → Ticket → ℚ) :
    avg (fun y => ∑ x∈s,c x y) = ∑ x∈s,avg (c x) := by
  unfold avg
  rw [sum_comm, sum_div]

theorem meanCost (l : 12 ≤ t) (u : t ≤ 37) :
    avg (axis f k t) ≤ 11/4 := by
  unfold axis
  rw [avgPlus,avgConst,averageSum]
  refine le_trans (b:=1+∑ i∈range 4, ((64*size i+1:ℤ):ℚ)*(bump i*(1/2048))) ?_ ?_
  · apply add_le_add_right
    apply sum_le_sum
    intro i hi
    have small := mem_range.mp hi
    rw [averageSum]
    have eq : ((bar i).card:ℚ) = ((64*size i+1:ℤ):ℚ) := by
      rw [bar,Int.card_Icc,sub_zero]
      exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ 64*size i+1 by have := size_pos i;omega)
    rw [←eq,←nsmul_eq_mul,←sum_const]
    apply sum_le_sum
    intro x _
    unfold activeCost
    rw [avgTimes]
    exact mul_le_mul_of_nonneg_left (atMostOne k _ _ (by omega) (by omega)) (bumpLo _)
  norm_num [sum_range_succ,bump,tilt,size]
#print axioms meanCost
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
