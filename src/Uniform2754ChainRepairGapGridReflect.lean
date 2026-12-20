import Uniform2754ChainRepairGapPoolGrid

/-! Reflecting the interval and the slot together preserves the full grid fee,
including the clipped alias rate and the two half-weight endpoints. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Walk
open Finset
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
noncomputable section
set_option maxHeartbeats 1000000

def reflected (g : ℤ) (z : Spot) : Spot := (z.1,g*size z.1-z.2)

theorem reflected_twice (g : ℤ) (z : Spot) : reflected g (reflected g z) = z := by
  simp [reflected]

theorem reflected_mem {g : ℤ} {a : ℕ} {z : Spot} (hz : z ∈ slotsHere g a) :
    reflected g z ∈ slotsHere g a := by
  simp only [slotsMem,reflected] at *
  omega

private theorem reverseHit (g y x : ℤ) {j : ℕ} (hj : j ≤ 10) (z : Spot)
    (hit : canFollow y x j z) :
    canFollow (2048-y-g) (size j-x) j (reflected g z) := by
  simp only [canFollow,reflected,Geometry.reaches,Geometry.same] at *
  obtain ⟨w,hw,hi,e⟩ := hit
  refine ⟨size (11+z.1-j)-1-w,by omega,by omega,?_⟩
  have length : size (11+z.1-j)*size j = 2048*size z.1 := by
    rw [← size_add,Nat.sub_add_cancel (by omega),size_add]
    rfl
  have left : size (11+z.1-j)*(1024+(size j-x))+(size (11+z.1-j)-1-w) =
      2049*size (11+z.1-j) + size (11+z.1-j)*size j - 1 -
        (size (11+z.1-j)*(1024+x)+w) := by ring
  have right : size z.1*(2048-y-g)+(1024+(g*size z.1-z.2)) =
      2048*size z.1+2048-(size z.1*y+(1024+z.2)) := by ring
  rw [left,length,right]
  omega

theorem reverseRate (g y x : ℤ) {j : ℕ} (hj : j ≤ 10) (z : Spot) :
    following (2048-y-g) (size j-x) j (reflected g z) = following y x j z := by
  have h : canFollow (2048-y-g) (size j-x) j (reflected g z) ↔ canFollow y x j z := by
    refine ⟨fun f => ?_,reverseHit g y x hj z⟩
    have b := reverseHit g _ _ hj _ f
    rw [reflected_twice,sub_sub_cancel,show 2048-(2048-y-g)-g=y by omega] at b
    exact b
  unfold following
  by_cases ok : canFollow y x j z
  · rw [if_pos ok,if_pos (h.mpr ok)]
    rfl
  rw [if_neg ok,if_neg (mt h.mp ok)]

theorem reverseSupplement (g : ℤ) (a : ℕ) (D x : ℚ) (V : ℕ → ℚ) (z : Spot) :
    Grouped.supplement ⟨a,g,0,[]⟩ D x V (reflected g z) =
      Grouped.supplement ⟨a,g,0,[]⟩ D x V z := by
  have w : slotWeight g a (reflected g z) = slotWeight g a z := by
    unfold reflected slotWeight
    dsimp only
    by_cases t : z.2 = 0 ∨ z.2 = g * size z.1
    · rw [if_pos t,if_pos (by omega)]
    rw [if_neg t,if_neg (by omega)]
  unfold Grouped.supplement delta
  rw [w]
  rfl

theorem reverseFee (g : ℤ) (a : ℕ) (D o x : ℚ) (V : ℕ → ℚ) (y t : ℤ) {j : ℕ}
    (hj : j ≤ 10) :
    gridFee 0 g a D o x V (2048-y-g) (j,size j-t) = gridFee 0 g a D o x V y (j,t) := by
  have edge : GapEdges.edge (j,size j-t) = GapEdges.edge (j,t) := by
    simp only [GapEdges.edge,GapEdges.span]
    split_ifs <;> first | rfl | omega
  have fee : GapEdges.aliasFee (j,size j-t) = GapEdges.aliasFee (j,t) := by
    by_cases eq : j=10
    · subst j
      have d : GapEdges.dist (size 10-t) = GapEdges.dist t := by
        unfold GapEdges.dist
        rw [show size 10 = 1024 by decide,sub_sub_cancel,min_comm]
      simp only [GapEdges.aliasFee,GapEdges.raw,d]
    simp [GapEdges.aliasFee,GapEdges.raw,eq]
  simp only [gridFee,add_zero,edge,fee,Extra.bonus]
  congr 2
  symm
  apply sum_bij' (fun z _ => reflected g z) (fun z _ => reflected g z)
  · exact fun _ h => reflected_mem h
  · exact fun _ h => reflected_mem h
  · exact fun z _ => reflected_twice g z
  · exact fun z _ => reflected_twice g z
  intro z _
  simp only [SheetMass.slotRate,reverseRate g y t hj,reverseSupplement]

#print axioms reverseRate
#print axioms reverseFee
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Walk
