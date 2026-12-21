import Uniform2754ChainRepairGapLoadFinal
import Uniform2754ChainRepairGapRouted
import Uniform2754ChainRepairGapRootPaid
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


namespace Forest
open Paired.Forest
variable {j : ℕ} {i : Fin 63} {b : Fin 11} {c : ℕ}

def ProjectedTicket (n : ℕ) (k : Fin 3) (hj : j < 26) (w : WindowPlan j i) (hw : w.depth ≤ 11)
    (M : ℕ → ℚ) (q : ℚ) :=
  ∃ (B m : ℕ) (v : ℕ → ℕ) (u D o R : ℚ) (Z : Scale) (W : ℕ → ℚ),
    Plan.Projected n B v ∧ j+12 ≤ B ∧ Route n (j+1) m u ∧ j+1 ≤ m ∧ m ≤ B ∧
    1 ≤ D ∧ 0 ≤ o ∧ 0 ≤ R ∧ (∀ h,Z.V h 0=0) ∧
    (∀ h ≤ n,M h ≤ R * o^h) ∧
    (∀ h ≤ n,h≠1 → ∃ (T : Finset Layout) (x : ℚ),
      Exhaustive n i T ∧ 0 ≤ x ∧ 0 < x^h ∧
      R*cost (emptyRoster n k hj w hw) T D o x (Grouped.read Z h)/x^h ≤ W h) ∧
    Grouped.linear (Coins.Integers.census v) (j+12) B m u n W ≤
      D^(need n (j+12) w.depth w.width)*q

/-- The direct path only needs the zeroth moment of the secondary window. -/
def DirectTicket (n : ℕ) (k : Fin 3) (hj : j < 26) (w : WindowPlan j i) (hw : w.depth ≤ 11)
    (M : ℕ → ℚ) (q : ℚ) :=
  0 < j ∧ ∃ (p D o R : ℚ) (Z : Scale) (T : Finset Layout),
    Route n (j+1) 44 p ∧ 1 ≤ D ∧ 0 ≤ o ∧ 0 ≤ R ∧
    (∀ h ≤ n, M h ≤ R * o^h) ∧ Exhaustive n i T ∧
    p * (R * cost (emptyRoster n k hj w hw) T D o 0 (Grouped.read Z 0)) ≤
      D^(need n (j+12) w.depth w.width)*q

def RoutedTicket (n : ℕ) (k : Fin 3) (hj : j < 26) (w : WindowPlan j i) (hw : w.depth ≤ 11)
    (M : ℕ → ℚ) (q : ℚ) :=
  DirectTicket n k hj w hw M q ∨ ProjectedTicket n k hj w hw M q

def Menu (n : ℕ) (k : Fin 3) (hj : j < 26) (w : WindowPlan j i) (hw : w.depth ≤ 11)
    (l : ℕ) (M : ℕ → ℚ) (q : ℚ) :=
  Receipt n k hj w hw l M q ∨ RoutedTicket n k hj w hw M q

theorem rootMenu (lo : 29 ≤ n) (hi : n ≤ 73)
    (w : WindowPlan 0 i) (hw : w.depth ≤ 11) {q : ℚ}
    (test : Menu n k (by decide : 0 < 26) w hw 1 (rootM k n) q) :
    occurrenceCost (lengthEvent 0 i) k n ≤ Load.unitCap k * q := by
  rcases test with e|e
  · exact viaRoot lo hi w hw e
  rcases e with e|⟨B,m,v,u,D,o,R,Z,W,cert,cut,route,start,stop,hd,ho,hr,zero,roll,tiles,bill⟩
  · exact (Nat.lt_irrefl 0 e.1).elim
  have all : ∀ h,rootM k n h ≤ R*o^h := by
    intro h
    by_cases t : h ≤ n
    · exact roll _ t
    rw [rootM,startEnd k (not_le.mp t)]
    exact mul_nonneg hr (pow_nonneg ho _)
  have a := rootPaid (k:=k) lo hi w hw cert cut route start stop hd ho hr all Z zero W
  have pos := pow_pos (show 0 < D by linarith) (need n 12 w.depth w.width)
  apply le_of_mul_le_mul_left _ pos
  rw [mul_left_comm (D^_) (Load.unitCap k)] 
  refine le_trans (a ?_) (mul_le_mul_of_nonneg_left bill (Load.capPos _))
  intro h t p
  obtain ⟨T,x,ex,hx,nz,y⟩ := tiles h t p
  refine ⟨T,x,coveredBy _ (layouts ex _),hx,nz,?_⟩
  simpa only [cost,geom,coarse,emptyRoster] using y
#print axioms rootMenu
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

