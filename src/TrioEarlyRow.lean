import TrioEarlyGroup
import TrioEarlyRight
namespace Short2755.Primary.TrioCross
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open Trio (Phys liftPath dest)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
open Cert (exactMean)

namespace Window
open Trio.Joint (wire Wire encode offset)
namespace Early
private theorem separate (x y : ℕ) (h : flippedEnd (x/64)=y/64%2049) (t : ℕ)
    (div : t/64=y/64) : toss x%2049 ≠ t%2049 := by
  let a := x/64
  have e : toss x/64=a := toss64 x
  have sd : toss a=a+1 ∨ toss a+1=a := by unfold toss; omega
  change toss a%2049=y/64%2049 at h
  have key : (64*toss a+t%64)%2049=t%2049 := by
    rw [←Nat.mod_add_mod,←Nat.mul_mod_mod,h,←div,Nat.mul_mod_mod,Nat.mod_add_mod,Nat.div_add_mod]
  intro ht
  have w : toss x%2049=(64*toss a+t%64)%2049 := ht.trans key.symm
  clear h key div ht
  rcases sd with sd|sd <;> omega
theorem selfZero (n u : ℕ) (hs : flippedEnd (n/64)=u/64%2049) (ht : supplies n u) : False := by
  rcases ht with ht|ht
  · exact separate n u hs u rfl ht
  exact separate n u hs (toss u) (toss64 u) ht

variable {q : ℕ}
theorem rowBase (U : Finset ℕ) (m : Fin q → ℕ) (j : Fin q) (y : ℕ)
    (h : ∀ n ∈ U, n/64=y ∧ supplies n (m j)) : U.card ≤ 2 := by
  let T := ({m j%2049,flippedEnd (m j)}:Finset ℕ)
  have maps : Set.MapsTo flippedEnd ↑U ↑T := by
    intro n hn
    exact mem_insert.mpr ((h n hn).2.imp_right mem_singleton.mpr)
  have inj : Set.InjOn flippedEnd ↑U := by
    intro n hn t ht e
    have eq := (h n hn).1.trans (h t ht).1.symm
    exact flipUnique n t (by omega) e
  exact (card_le_card_of_injOn _ maps inj).trans ((card_insert_le _ _).trans (by simp))
variable (S : Finset (Fin q)) (o : Fin q → ℕ) (t : Batch q)
def endings (k : Fin q) := back S o k (t k)
theorem rowRight (j : Fin q) (hj : j ∈ S) (y : ℕ) (U : Finset ℕ)
    (h : ∀ n ∈ U, n/64=y ∧ supplies n (endings S o t j) ∧ ∃ k, close n (endings S o t k)) :
    (U.card:ℚ) ≤ (rightPool S o y).F j t := by
  have base := rowBase U (endings S o t) j y (fun n hn => ⟨(h n hn).1,(h n hn).2.1⟩)
  by_cases emp : U.Nonempty
  · obtain ⟨n,hn⟩ := emp
    have e := h n hn
    have main := rMem n _ e.2.1
    rw [e.1] at main
    change _ ≤ flag (rMain y (endings S o t j)) +
      flag (potential (back S o) (rMain y) (rNext y) j t)
    rw [show flag (rMain y (endings S o t j))=1 by simp [flag,main]]
    by_cases key : potential (back S o) (rMain y) (rNext y) j t
    · rw [show flag (potential (back S o) (rMain y) (rNext y) j t)=1 by simp [flag,key]]
      norm_num
      exact_mod_cast base
    have one : U.card ≤ 1 := by
      have same (a) (ha : a ∈ U) : a%2049=endings S o t j%2049 := by
        by_contra ne
        obtain ⟨d,m,k,w⟩ := h a ha
        have r := rNextMem a _ _ m ne w
        rw [d] at r
        have neq := (witnessNear _ _ _ m ne w).1
        exact key ⟨main,k,fun h' => neq (by rw [h']),r⟩
      apply card_le_one.mpr
      intro a ha b hb
      have d := (h a ha).1.trans (h b hb).1.symm
      have z := (same a ha).trans (same b hb).symm
      omega
    exact (show (U.card:ℚ)≤1 by exact_mod_cast one).trans (le_add_of_nonneg_right (bounds _).1)
  rw [not_nonempty_iff_eq_empty.mp emp,card_empty,Nat.cast_zero]
  exact add_nonneg (bounds _).1 (bounds _).1
#print axioms rowRight
end Early
end Window
end
end Short2755.Primary.TrioCross
