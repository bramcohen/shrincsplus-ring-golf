import BillRoll
namespace Short2755.Primary.Trio.Track
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
attribute [local irreducible] edge Joint.read wire lowPos lastBit

theorem saveLast (v x : Path) (limit k m j : ℕ) (prev : Option ℕ) (win : m+k=44)
    (history : m<limit → beforeMark v x prev m j)
    (n : ℕ) (hn : n<44)
    (touched : n<limit ∧ touch (edge v n) (edge x n))
    (final : ∀ i, n < i → i<limit → ¬touch (edge v i) (edge x i))
    (reachable : m ≤ n ∨ prev=some n) :
    rawCost (fresh v x prev) (scan (strip v x limit) m j k).marks * boost v x n ≤
      prepaid v x prev * roll v x limit prev m k := by
  induction k generalizing m j prev with
  | zero =>
    have p := reachable.resolve_left (by omega)
    rw [p,scan,rawCost,roll,prepaid,one_mul,mul_one]
  | succ k ih =>
    by_cases e : m<limit ∧ touch (edge v m) (edge x m)
    · have t : strip v x limit m = some (edge v m) := if_pos e
      have r : m+1 ≤ n ∨ some m=some n := by
        by_cases l : m < n
        · exact .inl l
        by_cases eq : m=n
        · exact .inr (by rw [eq])
        exact (final _ (by omega) e.1 e.2).elim
      simp only [scan,t,rawCost,roll,if_pos e]
      have a := advanced v x prev m j (by omega) (history e.1) e.2
      have b := ih (m+1) 0 (some m) (by omega) (fun _ => ⟨rfl,e.2,fun _ _ _ => by omega⟩) r
      rw [allOrdinary _ (by intro l; cases l.1),prepaid] at b
      have nonneg : 0 ≤ prepaid v x prev * localCost v x prev m := by
        apply le_trans _ a
        split <;> simp only [Mark.firstRate,Mark.rate] <;> positivity
      rw [mul_assoc,←mul_assoc (prepaid v x prev)]
      exact mul_le_mul a b (mul_nonneg (volumeNN _) (zero_le_one.trans (boostNN v x n))) nonneg
    · have t : strip v x limit m = none := if_neg e
      simp only [scan,t,roll,if_neg e]
      apply ih _ _ _ (by omega)
      · intro a
        exact noMark v x _ _ _ (history (by omega)) (fun c => e ⟨by omega,c⟩)
      · rcases reachable with u|u
        · have ne : m ≠ n := by rintro rfl; contradiction
          exact .inl (by omega)
        · exact .inr u

theorem saved (x : Phys) (v : Path) (n : ℕ)
    (touched : n<43 ∧ touch (edge v n) (edge (liftPath x) n))
    (final : ∀ i, n < i → i<43 → ¬touch (edge v i) (edge (liftPath x) i)) :
    mass (truncated x v 43) * boost v (liftPath x) n ≤ rolled x v 43 := by
  rw [exactProfile,rolled,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by unfold startMass; split <;> norm_num)
  have z := saveLast v (liftPath x) 43 44 0 0 none (by decide) (fun _ => ⟨rfl,fun _ _ => by omega⟩)
    n (by omega) touched final (.inl (Nat.zero_le _))
  rwa [prepaid,one_mul] at z
#print axioms saved
end
end Short2755.Primary.Trio.Track
