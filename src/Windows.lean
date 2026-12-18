import AgeTable
import LastGap
import Cohort
import Signal
namespace Short2755.Primary.Trio.Track
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

attribute [local irreducible] edge Joint.read wire lowPos lastBit

theorem shiftAt (v x : Path) (n : ℕ) (hn : n+1≤44) :
    rel (edge v (n+1)) (edge x (n+1)) = shift (edge v n) (edge x n) := by
  unfold shift
  rw [relative,edgeChild _ _ hn,edgeChild _ _ hn]
  omega

theorem longBound (v x : Path) (n j : ℕ) (h : n+j<44) (δ : ℤ)
    (u : rel (edge v n) (edge x n) = δ%2049) (y : δ=1 ∨ δ= -1)
    (w : fires v x (n+j)) : 10≤j :=
  (back v x n j h δ u (by omega) w.1 w.2).2.1 y

theorem topLong (v x : Path) (c : touch (edge v 0) (edge x 0)) :
    ¬fires v x 10 := by
  have s : v.1.val%16 = x.1.val%16 := by
    by_contra u
    exact quietTop v x (by decide : 0<7) u c
  have p : (edge v 0).1=(edge x 0).1 := by
    apply Fin.ext
    rw [edge,edge]
    change Joint.read v 0 %2049=Joint.read x 0%2049
    rw [originRead,originRead,s]
  rcases shared _ _ p with a|a
  · exact oneTrigger v x 1 8 (by decide) (by decide) (.inl (nextMatch v x 0 (by decide) a.2.1))
  intro h
  exact (by decide : ¬10≤9) (longBound v x (0+1) 9 (by decide) _
    ((shiftAt v x 0 (by decide)).trans a.2.2) (sideRange _) h)

theorem earlyAges (v x : Path) (r s n j : ℕ) (hr : r<s) (hs : s < 14)
    (prev : offset r ≤ n ∧ n < offset (r+1))
    (later : offset s ≤ n+1+j ∧ n+1+j < offset (s+1))
    (young : s-r≤2) (c : touch (edge v n) (edge x n)) :
    ¬fires v x (n+1+j) := by
  have f := offLe (show s+1 ≤ 14 by omega)
  rcases (ages r s n j hr hs prev later).1 young with a|⟨rfl,rfl⟩
  · exact oneTrigger v x n j (by omega) a c
  · exact topLong _ _ c

theorem noSecond (v x : Path) (r n m : ℕ) (hr : r < 14) (a : offset r ≤ n)
    (b : m < offset (r+1)) (e : n < m) (c : touch (edge v n) (edge x n)) :
    ¬fires v x m := by
  have f := offLe (show r+1 ≤ 14 by omega)
  have d := (schedule r hr).2.2
  rw [nextOffset] at b f
  have p := oneTrigger v x n (m-n-1) (by omega) (by omega) c
  rwa [show n+1+(m-n-1)=m by omega] at p

theorem noFinal (v : Path) (x : Phys) (n : ℕ) (h : 37≤n) (hn : n<43)
    (c : touch (edge v n) (edge (liftPath x) n))
    (hy : 0<wanted x ∧ wanted x<2048) (hz : 0<other x ∧ other x<2048) :
    echo x v = none :=
  noJointAlias v x n (42-n) (by omega) (by omega) c hy hz
#print axioms earlyAges
#print axioms noSecond
#print axioms noFinal
end
end Short2755.Primary.Trio.Track
