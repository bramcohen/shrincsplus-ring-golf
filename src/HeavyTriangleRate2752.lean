import HeavyTrianglePrice2752
import HeavyProfileQuote2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace RouteDigits

open Cover
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Reentry.Uniform2754.HighSource

open Packed Fourth.Batch40
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
variable {p : Fin 44} {d : ℕ}

open JointPrice Reentry.Uniform2754.HighSource.LateCount
open _root_.Alias29.FastEnd

open Reentry.Uniform2754.HighSource.LateCount.Full

def shortRate (L : Book) (p : Fin 44) (n d : ℕ) (z : Key) :=
  if 40 ≤ p.val then
    fastCoeff z.2 n d * (sizeFactor d * atDegree (span p.val) d (fun _ => 1) *
      Triangle.quote p.val n z.2.recent z.1 0 + sizeFactor d * carried p d 44 *
      Triangle.quote p.val n z.2.recent z.1 1)
  else if d < 11 then
    fastCoeff z.2 n d * (offA p d * read40 L p.val n z.2.recent z.1 0 +
      carried p d 40 * read40 L p.val n z.2.recent z.1 1)
  else fastTail p n z

theorem short_eq (L : Book) (p : Fin 44) {n : ℕ}
    {z : Key} (hz : z ∈ cells n) (d : ℕ) :
    shortRate L p n d z = fastRate L p n d z := by
  obtain ⟨ca,an⟩ := valid_cell hz
  by_cases h : 40 ≤ p.val
  · simp only [shortRate,fastRate,if_pos h,Triangle.quote_eq h p.isLt ca an 0 (by decide),
      Triangle.quote_eq h p.isLt ca an 1 (by decide)]
  · simp only [shortRate,fastRate,if_neg h]

def shortTop (L : Book) (p : Fin 44) (n d : ℕ) :=
  (insert (0:ℚ) ((cells n).image (shortRate L p n d))).max' (by simp)

theorem short_top (L : Book) (p : Fin 44) {n : ℕ} (d : ℕ) :
    shortTop L p n d = fastTop L p n d := by
  have e : (cells n).image (shortRate L p n d) = (cells n).image (fastRate L p n d) :=
    image_congr fun _ hz => short_eq L p hz d
  unfold shortTop fastTop
  simp only [e]

#print axioms short_eq
#print axioms short_top
end RouteDigits
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
