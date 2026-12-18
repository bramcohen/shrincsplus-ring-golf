import WrapPhysical
import Truncate
namespace Short2755.Primary.Trio.Track
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
attribute [local irreducible] edge Joint.read wire lowPos lastBit headPattern bucket physicalRate

def border (x : Phys) :=
  wanted x=0 ∨ wanted x=1 ∨ wanted x=2047 ∨ wanted x=2048

def occupancyRate (j : ℕ) : ℚ :=
  if j<2 then 1/2 else if j<5 then 1/8 else if j<8 then 1/64 else 1/256

theorem byAge (x : Phys) (hx : border x) (w : Path) :
    ∃ j, 1≤j ∧ j<44 ∧ (headPattern x w).rest = 2*2^j ∧
      (physicalRate x (bucket x w)).2 ≤ mass (headPattern x w) * occupancyRate j := by
  obtain ⟨j,lo,hi,rest,last⟩ := duration x w
  refine ⟨j,lo,hi,rest,?_⟩
  have z := oldHit x _ _ (realizesHead x w) j hi rest
  by_cases a : j<2
  · rw [occupancyRate,if_pos a]
    exact z.1
  by_cases b : 8≤j
  · rw [occupancyRate,if_neg a,if_neg (by omega),if_neg (by omega)]
    exact z.2 b
  obtain ⟨m,c⟩ := last (by omega)
  let p := headPattern x w
  have t : (physicalRate x (bucket x w)).2 ≤ umean Path (fun v =>
      if realizes v p ∧ Joint.terminal v (wanted x) (lastBit (liftPath x)) then 1 else 0) := by
    rw [physicalRate]
    apply umean_mono
    intro v
    split
    · rename_i h
      obtain ⟨u,d⟩ := c v h.1
      rw [if_pos ⟨realizesHead x w v h.1, exactExcluded x _ v (42-j) j (by omega) (by omega)
        u (d (by omega)) h.2⟩]
    · split <;> norm_num
  apply (t.trans (grouped p _ _ _ rest (fun h => (m h).elim))).trans
  apply mul_le_mul_of_nonneg_left _ (massNN p)
  have small : (2:ℕ)^j ≤ 128 := pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (show j ≤ 7 by omega)
  apply (div_le_div_of_nonneg_right (Nat.cast_le.mpr (seamShort _ _ _ small hx)) (by positivity)).trans
  exact (by decide +kernel : ∀ k < 8, 2≤k → (1:ℕ)/(2*((2^k:ℕ):ℚ)) ≤ occupancyRate k) j (by omega) (by omega)

def timeLeft (x : Phys) (hx : border x) (w : Path) := (byAge x hx w).choose

theorem exceptional {J : Type} [DecidableEq J] (s : Finset J) (x : Phys) (hx : border x)
    (v : J → Path) (g : ℕ → ℚ) (nn : ∀ n, 0 ≤ g n) (inc : Monotone g) :
    totalCost s (fun i => physicalRate x (bucket x (v i))) g ≤
      (∏ i ∈ s, mass (headPattern x (v i))) *
        totalCost s (fun i => bern (occupancyRate (timeLeft x hx (v i)))) g := by
  apply jointDomination s _ _ _ _ _ _ _ _ nn inc
  · exact fun i _ => (feasible x _ _ (realizesHead x (v i))).1
  · exact fun i _ => (byAge x hx (v i)).choose_spec.2.2.2
  · exact fun i _ => (feasible x _ _ (realizesHead x (v i))).2
  · intro i _
    unfold occupancyRate
    split_ifs <;> norm_num

#print axioms byAge
#print axioms exceptional
end
end Short2755.Primary.Trio.Track
