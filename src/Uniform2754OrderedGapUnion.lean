import Uniform2754OrderedGapMoment

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 20000
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
def tailEvent58 (j : ℕ) : Occurrence := fun k _ a r =>
  ∃ x : Site, Many.roots ⟨x,(firstFrame k r j).reverse⟩ (Event.tapes k a) (j+12) (46-(j+12)) 58

theorem tailPrice58 (k : Fin 3) {j : ℕ} (lo : 29 ≤ n) (hi : n ≤ 73) (early : j < 26) :
    occurrenceCost (tailEvent58 j) k n ≤ Load.unitCap k * (2049*longRate58 n (j+12)) := by
  let B (r : Ticket) (x : Site) (a : Bucket n) :=
    Many.roots ⟨x,(firstFrame k r j).reverse⟩ (Event.tapes k a) (j+12) (46-(j+12)) 58
  have h := casesCost k n (tailEvent58 j) (fun _ => univ) B (fun _ _ => longRate58 n (j+12))
    (by
      intro r a m
      obtain ⟨x,e⟩ := m
      exact ⟨x,mem_univ _,e⟩)
    (fun r x _ => longRateBound58 k ⟨x,(firstFrame k r j).reverse⟩ lo hi (by omega) (by omega))
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,avgConst] using h


/-- All lengths from 58 to 63 admit the same initial 58-site witness. -/
theorem split58 {k : Fin 3} {j : ℕ} {a : Bucket n} {r : Ticket}
    (lo : 29 ≤ n) (hi : n ≤ 73) (early : j < 26) (h : shortBranch j k n a r) :
    (∃ i : Fin 57, lengthEvent j ⟨i.val, by omega⟩ k n a r) ∨ tailEvent58 j k n a r := by
  obtain ⟨i,u⟩ := byLength lo hi early h
  by_cases small : i.val < 57
  · exact Or.inl ⟨⟨i.val,small⟩,u⟩
  right
  obtain ⟨y,xs,ys,s,_⟩ := u.2.2.2
  obtain ⟨⟨x,z⟩,rev,_,roots⟩ := subFrame s 0 58 le_rfl (by decide) (by omega)
  refine ⟨x,?_⟩
  change z = _ at rev
  subst z
  exact roots

def component58 (j : ℕ) (i : Fin 58) : Occurrence :=
  if h : i.val < 57 then lengthEvent j ⟨i.val,by omega⟩ else tailEvent58 j

theorem short58 (k : Fin 3) {j : ℕ} (lo : 29 ≤ n) (hi : n ≤ 73) (early : j < 26) :
    occurrenceCost (shortBranch j) k n ≤
      (∑ i : Fin 57, occurrenceCost (lengthEvent j ⟨i.val,by omega⟩) k n) +
      Load.unitCap k * (2049*longRate58 n (j+12)) := by
  refine le_trans (b:=∑ i, occurrenceCost (component58 j i) k n) ?_ ?_
  · simp_rw [targetCost,←mul_sum,←avgSeries]
    apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
    apply avgMono
    intro r
    apply bucketUnion _ _ (fun i a => component58 j i k n a r) _ _ (fun _ _ => le_rfl)
    intro a u
    rcases split58 lo hi early u with ⟨i,v⟩|v
    · refine ⟨i.castSucc,mem_univ _,?_⟩
      rw [component58,dif_pos (show i.castSucc.val < 57 from i.isLt)]
      exact v
    refine ⟨Fin.last 57,mem_univ _,?_⟩
    rw [component58,dif_neg (show ¬ (Fin.last 57).val < 57 by decide)]
    exact v
  rw [Fin.sum_univ_castSucc]
  refine add_le_add ?_ ?_
  · refine le_of_eq (sum_congr rfl fun i _ => ?_)
    rw [component58,dif_pos (show i.castSucc.val < 57 from i.isLt)]
    rfl
  rw [component58,dif_neg (show ¬ (Fin.last 57).val < 57 by decide)]
  exact tailPrice58 k lo hi early

#print axioms short58
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
