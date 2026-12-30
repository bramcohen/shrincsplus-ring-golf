import HeavyPackedClose2752
import HeavyPackedForty2752
import HeavyFiniteDate2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace Packed

open JointPrice
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Alias29.FastEnd

def quoteAt (L : Book) (p : Fin 44) (n d : ℕ) (z : Key) : ℚ :=
  if 40 ≤ p.val then
    z.2.coeff n d * (off44 p d * read44 p.val n z.2.recent z.1 0 +
      carry44 p d * read44 p.val n z.2.recent z.1 1)
  else if d < 11 then
    z.2.coeff n d * (off40 p d * read40 L p.val n z.2.recent z.1 0 +
      carry40 p d * read40 L p.val n z.2.recent z.1 1)
  else priceTail p n z

theorem valid_cell {n : ℕ} {z : Key} (hz : z ∈ cells n) :
    z.1 ≤ z.2.recent ∧ z.2.recent ≤ n := by
  obtain ⟨pair,ca,_⟩ := mem_filter.mp hz
  refine ⟨ca,?_⟩
  have g : z.2 ∈ grid n := (mem_product.mp pair).2
  obtain ⟨b,hb,e⟩ := mem_image.mp g
  rw [← e]
  exact Nat.le_of_lt_succ (mem_range.mp (mem_product.mp hb).1)

theorem quote_eq (L : Book) (ok : L.valid) {p : Fin 44} (lo : 36 ≤ p.val)
    {n d : ℕ} {z : Key} (hz : z ∈ cells n) :
    price p n d z = quoteAt L p n d z := by
  obtain ⟨ca,an⟩ := valid_cell hz
  by_cases h : 40 ≤ p.val
  · simp only [price,quoteAt,if_pos h,factor44,
      read44_eq h p.isLt ca an 0 (by decide),read44_eq h p.isLt ca an 1 (by decide)]
  · have hi : p.val < 40 := lt_of_not_ge h
    simp only [price,quoteAt,if_neg h,factor40,
      read40_eq L ok lo hi ca an 0 (by decide),read40_eq L ok lo hi ca an 1 (by decide)]

def ceilingAt (L : Book) (p : Fin 44) (n d : ℕ) :=
  (insert (0:ℚ) ((cells n).image (quoteAt L p n d))).max' (by simp)

theorem ceiling_eq (L : Book) (ok : L.valid) {p : Fin 44} (lo : 36 ≤ p.val)
    (n d : ℕ) : topPrice p n d = ceilingAt L p n d := by
  have e : (cells n).image (price p n d) = (cells n).image (quoteAt L p n d) :=
    image_congr fun _ hz => quote_eq L ok lo hz
  unfold topPrice ceilingAt
  simp only [e]

#print axioms valid_cell
#print axioms quote_eq
#print axioms ceiling_eq
end Packed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
