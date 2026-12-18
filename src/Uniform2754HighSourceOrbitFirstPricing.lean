import Uniform2754HighSourceOrbitFirstPhysical
import Uniform2754HighSourceOrbitFirstNumeric
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 20000
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
theorem subLimit (lo : 29 ≤ n) (hi : n ≤ 73) (l : 12 ≤ t) (u : t < 46)
    (r : Many.roots f p t (46-t) g) (hg : 0 < g) (small : g ≤ 1024) :
    g.toNat ≤ Wave.window n (firstU n) (46-t) g.toNat := by
  have y := constrained lo hi l r hg (h:=0) (by omega) (by simpa [size] using small)
  obtain ⟨s,sub,c,_⟩ := y
  have eq : s=∅ := by simpa [slotsHere] using sub
  simp only [eq,sum_empty,need,Wave.residual,Nat.add_zero,if_neg (ne_of_lt u),
    show size 0=1 by decide,mul_one] at c
  omega

def lengthEvent (j : ℕ) (i : Fin 63) : Occurrence := fun k n a r =>
  let g := (i.val+1:ℤ)
  let f := firstFrame k r j
  let p := Event.tapes k a
  shortBranch j k n a r ∧
  g ≤ gapLimit n (j+12) ∧
  g.toNat ≤ Wave.window n (firstU n) (46-(j+12)) g.toNat ∧
  ∃ y xs ys, Split f p (j+1) y g xs ys ∧ xs.length + ys.length ≤ n+2 ∧
    subQuote n (j+1) g f p y

theorem byLength {j : ℕ} {k : Fin 3} {a : Bucket n} {r : Ticket}
    (lo : 29 ≤ n) (hi : n ≤ 73) (early : j < 26) (e : shortBranch j k n a r) :
    ∃ i, lengthEvent j i k n a r := by
  obtain ⟨y,g,xs,ys,s,c,d,b⟩ := physical lo hi early e.1
  have small : g < 64 := by
    by_contra! big
    obtain ⟨⟨x,z⟩,rev,_,roots⟩ := subFrame s 0 64 le_rfl (by decide) (by omega)
    apply e.2
    refine ⟨x,?_⟩
    change z = _ at rev
    subst z
    exact roots
  have pos := s.pos
  obtain ⟨_,_,_,roots⟩ := subFrame s 0 g le_rfl pos (by omega)
  let i : Fin 63 := ⟨g.toNat-1,by omega⟩
  refine ⟨i,?_⟩
  unfold lengthEvent
  dsimp only
  rw [show (i.val+1:ℤ)=g by unfold i;dsimp;omega]
  exact ⟨e,d,subLimit lo hi (by omega) (by omega) roots pos (by omega),y,xs,ys,s,c,b⟩

theorem shortUpper (k : Fin 3) {j : ℕ} (lo : 29 ≤ n) (hi : n ≤ 73) (early : j < 26) :
    occurrenceCost (shortBranch j) k n ≤ ∑ i, occurrenceCost (lengthEvent j i) k n := by
  simp_rw [targetCost,←mul_sum,←avgSeries]
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  apply avgMono
  intro r
  apply bucketUnion _ _ (fun i a => lengthEvent j i k n a r) _ _ (fun _ _ => le_rfl)
  intro a u
  obtain ⟨i,w⟩ := byLength lo hi early u
  exact ⟨i,mem_univ _,w⟩

theorem gapPrice {k : Fin 3} {j : ℕ} (active : Active k n)
    (lo : 29 ≤ n) (hi : n ≤ 73) (early : j < 26) :
    commonPrice k n * occurrenceCost (partialAt j 11) k n ≤
      commonPrice k n * (∑ i,occurrenceCost (lengthEvent j i) k n) + 1/2^20 := by
  rw [partitionGap,mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_left (shortUpper k lo hi early)
    (by unfold commonPrice Load.common; positivity)) (longEstimate active lo hi early)
#print axioms gapPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
