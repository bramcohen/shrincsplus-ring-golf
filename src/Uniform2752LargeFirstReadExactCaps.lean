import Uniform2752LargeFirstBooks
import Uniform2752InteriorBandSieveShortRef
import Mathlib

namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
open Finset
open Uniform2752InteriorBandSieveShortRef (intervals RES popc images)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000

open Uniform2752InteriorBandSieveShortRef (capsOf)
open Small.FirstBooks

def bookCaps : ℕ → List ℕ
  | 29 => [289,405,637,1101,2029]
  | 30 => [303,423,663,1143,2103]
  | 31 => [316,440,688,1184,2176]
  | 32 => [330,458,714,1226,2250]
  | 33 => [343,475,739,1267,2323]
  | 34 => [358,494,765,1308,2396]
  | 35 => [372,512,791,1351,2471]
  | 36 => [386,530,818,1394,2546]
  | 37 => [401,549,845,1437,2621]
  | 38 => [417,569,872,1480,2696]
  | 39 => [433,589,901,1524,2771]
  | 40 => [448,608,928,1568,2847]
  | 41 => [465,628,956,1612,2923]
  | 42 => [482,650,986,1657,3001]
  | 43 => [499,671,1015,1702,3077]
  | 44 => [518,694,1045,1748,3155]
  | 45 => [536,716,1075,1794,3233]
  | _ => []

theorem book_caps (q : ℕ) (lo : 29 ≤ q) (hi : q ≤ 45) :
    capsOf q (FirstBooks.K q) = bookCaps q := by
  interval_cases q <;> decide +kernel

theorem book_cap (q : ℕ) (lo : 29 ≤ q) (hi : q ≤ 45) (k : ℕ) (hk : k < 5) :
    (capsOf q (FirstBooks.K q)).getD k 0 = C q (k+2) := by
  rw [book_caps q lo hi]
  interval_cases q <;> interval_cases k <;> rfl

theorem book29_caps : capsOf 29 Q29.K = [289,405,637,1101,2029] :=
  book_caps 29 le_rfl (by decide)

theorem book29_cap (k : ℕ) (hk : k < 5) :
    (capsOf 29 Q29.K).getD k 0 = C 29 (k+2) :=
  book_cap 29 le_rfl (by decide) k hk

#print axioms book_cap
#print axioms book29_cap
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
