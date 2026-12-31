import TrioSuffix
namespace Short2755.Primary.Trio.Joint
open Finset ShrincsGolfCandidate.CodeW
open Grid.Join.CoverageSplit.Ledger.Terminal
open Grid.Join.CoverageSplit.Ledger.Terminal.Rank
open _root_.Short2755.Primary.Grid.Join.Measure
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
structure Event where
 paths : Finset Wire
 price : ℚ
 valid : (paths.card:ℚ) ≤ (16*2^44)*price
def ordinary (p : Pattern) : Event := ⟨allowed p,mass p,countBound p⟩
def finalBit (p : Pattern) (L s y b : ℕ) (hl : p.rest = 2*L) : Event where
 paths := projected p s y b
 price := mass p * ((area (s*L) L y).card / (2*(L:ℚ)))
 valid := by
  have h := projectedCount p L s y b hl
  rw [hl] at h
  have u := Nat.cast_le (α:=ℚ) |>.mpr h
  push_cast at u
  have a : 0 < L := by have := p.pos; omega
  rw [←mul_div_assoc,←mul_div_assoc,←mul_assoc]
  apply (le_div_iff₀ (by positivity : (0:ℚ) < 2*L)).mpr
  exact u.trans (mul_le_mul_of_nonneg_right (countBound p) (by positivity))
def unmarked (y b : ℕ) : Event where
 paths := univ.filter fun x => aligned y (x.val/2%2049) ∧ x.val%2=b
 price := 15/16 * ((area 0 (16*2^43) y).card / (30*2^43:ℚ))
 valid := by
  have h : (univ.filter fun x : Wire => aligned y (x.val/2%2049) ∧ x.val%2=b).card ≤
    (area 0 (16*2^43) y).card := by
   apply card_le_card_of_injOn (fun x : Wire => x.val/2)
   · intro x hx
     have u := x.isLt
     exact mem_filter.mpr ⟨mem_range.mpr (by change x.val/2<16*2^43; omega),
      by rw [zero_add]; exact (mem_filter.mp hx).2.1⟩
   · intro x hx z hz eq
     have a : x.val%2=b := (mem_filter.mp hx).2.2
     change x.val/2 = z.val/2 at eq
     have c : z.val%2=b := (mem_filter.mp hz).2.2
     exact Fin.ext (by omega)
  apply (Nat.cast_le.mpr h).trans
  exact le_of_eq (by ring)
#print axioms finalBit
#print axioms unmarked
end
end Short2755.Primary.Trio.Joint
