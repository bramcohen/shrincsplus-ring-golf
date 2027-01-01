import HeavyProfileDigits2752
import HeavyRouteDate2752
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

def fastCoeff (q : Profile) (n d : ℕ) : ℚ :=
  let x := _root_.Uniform2754.ProfileFit.Packed.poly q n
  ((_root_.Uniform2754.ProfileFit.Packed.digit x d *
    _root_.Uniform2754.ProfileFit.Packed.fact d : ℕ) : ℚ) / 2048^d

theorem coeff_eq {n : ℕ} (hn : n ≤ 45) {z : Key} (hz : z ∈ cells n) (e : ℕ) :
    fastCoeff z.2 n e = z.2.coeff n e := by
  have g : z.2 ∈ grid n := (mem_product.mp (mem_filter.mp hz).1).2
  obtain ⟨b,hb,a⟩ := mem_image.mp g
  have hp : z.2.high + z.2.mid ≤ 4 := by
    rw [← a]
    simp only [mem_product,mem_range] at hb
    change b.2.1 + b.2.2 ≤ 4
    omega
  exact (div_eq_iff (by positivity)).mpr
    (_root_.Uniform2754.ProfileFit.Packed.Heavy.spec z.2 hp n hn e)

def fastTail (p : Fin 44) (n : ℕ) (z : Key) :=
  (∑ e ∈ Icc 11 n, atDegree (span p.val) e (fun _ => 1) * (2 * fastCoeff z.2 n e)) *
    leafFactor n (p.val+1)

def fastRate (L : Book) (p : Fin 44) (n d : ℕ) (z : Key) :=
  if 40 ≤ p.val then
    fastCoeff z.2 n d * (sizeFactor d * atDegree (span p.val) d (fun _ => 1) *
      read44 p.val n z.2.recent z.1 0 + sizeFactor d * carried p d 44 *
      read44 p.val n z.2.recent z.1 1)
  else if d < 11 then
    fastCoeff z.2 n d * (offA p d * read40 L p.val n z.2.recent z.1 0 +
      carried p d 40 * read40 L p.val n z.2.recent z.1 1)
  else fastTail p n z

theorem fast_eq (L : Book) (p : Fin 44) {n : ℕ} (hn : n ≤ 45)
    {z : Key} (hz : z ∈ cells n) (d : ℕ) :
    fastRate L p n d z = RouteDigits.rate L p n d z := by
  simp only [fastRate,RouteDigits.rate,fastTail,RouteDigits.tail,coeff_eq hn hz]

def fastTop (L : Book) (p : Fin 44) (n d : ℕ) :=
  (insert (0:ℚ) ((cells n).image (fastRate L p n d))).max' (by simp)

theorem fast_top (L : Book) (p : Fin 44) {n : ℕ} (hn : n ≤ 45) (d : ℕ) :
    fastTop L p n d = routeTop L p n d := by
  have e : (cells n).image (fastRate L p n d) = (cells n).image (RouteDigits.rate L p n d) :=
    image_congr fun _ hz => fast_eq L p hn hz d
  unfold fastTop routeTop
  simp only [e]

#print axioms coeff_eq
#print axioms fast_eq
#print axioms fast_top
end RouteDigits
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
