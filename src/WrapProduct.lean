import TrioSeam
import WrapBound
import WrapMask
namespace Short2755.Primary.Trio.Track
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
attribute [local irreducible] edge Joint.read wire lowPos lastBit headPattern bucket alignedBit

theorem physicalWrap (x : Phys) (i : Fin 31) (hi : layer i = 0) (hx : border x)
    (v : Fin (load i) → Path) (g : ℕ → ℚ) (nn : ∀ n, 0 ≤ g n) (inc : Monotone g) :
    umean (Fin (load i) → Path) (fun B => if inside x v B then g (occupancy i B (dest i x)) else 0) ≤
      (∏ j, mass (headPattern x (v j))) *
        totalCost univ (fun j => bern (occupancyRate (timeLeft x hx (v j)))) g := by
  simp_rw [realCount x i hi]
  rw [priced]
  exact exceptional _ x hx v g nn inc

theorem atSeam (x : Phys) (h : seam x=0 ∨ seam x=2047 ∨ seam x=2048) : border x := by
  let b := Whole2049.bit (draw x) (code 16 13) 1
  have hb : b < 2 := Nat.mod_lt _ (by decide)
  have eq : wanted x = (seam x+b)%2049 := by
    rw [seam,Nat.mod_add_mod,wanted,lowPos]
    rfl
  unfold border
  rw [eq]
  omega

theorem polynomialWrap (x : Phys) (i : Fin 31) (hi : layer i = 0)
    (se : seam x=0 ∨ seam x=2047 ∨ seam x=2048)
    (v : Fin (load i) → Path) (g : ℕ → ℚ) (nn : ∀ n, 0 ≤ g n) (inc : Monotone g) :
    umean (Fin (load i) → Path) (fun B => if inside x v B then g (occupancy i B (dest i x)) else 0) ≤
      (∏ j, mass (headPattern x (v j))) *
        ∑ r ∈ range (load i+1), poly ((univ : Finset (Fin (load i))).toList.map
          (fun j => bern (occupancyRate (timeLeft x (atSeam x se) (v j))))) r * g r := by
  apply (physicalWrap x i hi (atSeam x se) v g nn inc).trans
  apply le_of_eq
  congr 1
  have t := groupCost (fun j => bern (occupancyRate (timeLeft x (atSeam x se) (v j))))
    (univ : Finset (Fin (load i))).toList (nodup_toList _) g
  simpa only [toList_toFinset,length_toList,card_univ,Fintype.card_fin,totalCost] using t

#print axioms polynomialWrap
#print axioms physicalWrap
#print axioms priced
end
end Short2755.Primary.Trio.Track
