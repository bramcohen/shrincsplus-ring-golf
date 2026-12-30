import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Choose.Bounds
import PairLaw
import RootAssembleLift
import RootFitsLayout
import RootFitsPayload
namespace Short2755.Primary.TrioRepair
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

variable {U : ℕ} {S : Set Choice} {x : ℕ}
theorem bottom (h : Known U S 13 3 x) : visit U S 13 3 x := by
  have e : width U 13 = 3 := rfl
  cases h with
  | seen v => exact v
  | lower _ k =>
    cases k with
    | seen v => exact v
    | merge l _ _ => omega
  | merge _ h _ => omega

def aligned (U : ℕ) (S : Set Choice) (x : ℕ) :=
  ∃ t ∈ S, pos U t 13 2 % 256 = x % 256

theorem projection : Known U S 13 2 x ↔ aligned U S x := by
  have e : width U 13 = 3 := rfl
  have stepE (a b : ℕ) : step U 13 2 a b = (2*a+b)%512 := rfl
  constructor
  · intro h
    cases h with
    | seen v =>
      obtain ⟨t,ht,rfl⟩ := v
      exact ⟨t,ht,rfl⟩
    | merge _ _ both =>
      by_cases hs : sent U S 13 2 (step U 13 2 x 0) 0
      · obtain ⟨t,ht,k,_⟩ := hs
        refine ⟨t,ht,?_⟩
        rw [RootPrice.sib,stepE,stepE] at k
        omega
      · obtain ⟨t,ht,k⟩ := bottom (both 0 (by decide) hs)
        refine ⟨t,ht,?_⟩
        change step U 13 2 (pos U t 13 2) (Whole2049.bit t (code U 13) 2) = _ at k
        rw [stepE,stepE] at k
        have p : Whole2049.bit t (code U 13) 2 < 2 := Nat.mod_lt _ (by decide)
        omega
  · rintro ⟨t,ht,k⟩
    refine .merge (by decide) (by rw [e];decide) ?_
    intro b hb no
    have p : Whole2049.bit t (code U 13) 2 < 2 := Nat.mod_lt _ (by decide)
    by_cases h : Whole2049.bit t (code U 13) 2 = b
    · refine .seen ⟨t,ht,?_⟩
      change step U 13 2 (pos U t 13 2) (Whole2049.bit t (code U 13) 2) = _
      rw [stepE,stepE]; omega
    · exfalso
      apply no
      refine ⟨t,ht,?_,Nat.zero_le _⟩
      rw [RootPrice.sib,stepE,stepE]
      omega

def signal (U : ℕ) (S : Set Choice) (x b : ℕ) :=
  aligned U S (step U 13 1 x b) ∨ sent U S 13 1 (step U 13 1 x b) 0

theorem paired (no : ¬visit U S 13 1 x) :
    Known U S 13 1 x ↔ signal U S x 0 ∧ signal U S x 1 := by
  have e : width U 13 = 3 := rfl
  constructor
  · intro h
    cases h with
    | seen v => contradiction
    | merge _ _ both =>
      have hit (b : ℕ) (hb : b<2) : signal U S x b :=
        or_iff_not_imp_right.mpr fun t => projection.mp (both b hb t)
      exact ⟨hit _ (by decide),hit _ (by decide)⟩
  · intro h
    refine .merge (by decide) (by rw [e];decide) ?_
    intro b hb t
    apply projection.mpr
    have a : signal U S x b := by interval_cases b;exact h.1;exact h.2
    exact a.resolve_right t

#print axioms projection
#print axioms paired
end
end Short2755.Primary.TrioRepair
