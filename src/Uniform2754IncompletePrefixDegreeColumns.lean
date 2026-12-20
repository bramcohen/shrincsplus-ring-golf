import Uniform2754IncompletePrefixDegreeRoll
import Uniform2754IncompletePrefixColumnProduct
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
namespace Stem

theorem degreeColumns (D : Ledger q) (M : ℕ → ℚ≥0)
    (stored : ∀ m ≤ q, D.moment m ≤ M m) (d : ↥(Layout.catalog j k L q))
    (s : Finset Spot) (u : Fin q → Spot) (B : Spot → ℚ) (nn : ∀ z, 0 ≤ B z)
    (cap : ∀ i ∈ (plain d).old, ∑ z ∈ s, flat d i z ≤ B (u i)) :
    D.moment (Layout.plan d).pattern.degree * columns (flat d) s ≤
      SheetMass.reuse B (Stopped.leaf M q s.card (Layout.plan d).pattern.degree)
        ((plain d).old.map u) s.card := by
  let ys := (plain d).old
  have degree : ys.length = (Layout.plan d).pattern.degree :=
    (nameLength (plain d).marks).symm
  have card : (unused univ ys).card = q-ys.length := by
    unfold ys
    rw [Source.unusedOld,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
      Source.old,nameLength]
  have base (b : Finset Spot) (_ : b ⊆ s) (h : s.card ≤ ys.length+b.card) :
      D.moment ys.length * restrictedBill (flat d) (unused univ ys) b ≤
        Stopped.leaf M q s.card ys.length b.card := by
    have price (i : Fin q) (hi : i ∈ unused univ ys) (z : Spot) (_ : z ∈ b) :
        flat d i z = 1/2048 := by
      unfold ys Source.old at hi
      rw [flat,Source.rate,if_neg ((unusedMem _ _ _).mp hi).2]
    have lim := fallingBound _ _ price
    rw [card] at lim
    refine (mul_le_mul_of_nonneg_left lim (D.momentNN _)).trans ?_
    rw [mul_comm]
    refine (D.pad _ _).trans ?_
    unfold Stopped.leaf
    split
    · rename_i e
      exact stored _ e.2
    exact le_of_eq (D.vanish (by omega))
  have lim := degreeRoll (flatNN d) (D.momentNN ys.length) nn
    (Stopped.leafNN M q s.card ys.length) univ s ys u (c := s.card) (d := ys.length)
    (by omega) cap base
  rw [←degree]
  simpa [restrictedBill,choices,fee,columns,ys] using lim

#print axioms degreeColumns
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
