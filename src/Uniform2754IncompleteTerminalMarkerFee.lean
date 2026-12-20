import Uniform2754IncompleteTerminalRho
import Uniform2754IncompleteTerminalEdge
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
namespace Terminal
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
variable {k : Fin 3} {B : ℕ} {r : Ticket} {b : Bucket n} {s : Finset (Fin n)}
open _root_.Uniform2754.IncompleteRows (Roots)
variable {R : Roots} {a l j d q : ℕ}

theorem decreasing (ok : Rates R) (ha : a ≤ 8) (flag : Bool)
    (hr : flag = true → 2 ≤ q ∧ q ≤ 28) (le : l ≤ d) (hd : d ≤ 9) :
    quoteAt (rates R a q 0) flag d ≤ quoteAt (rates R a q 0) flag l := by
  induction d,le using Nat.le_induction with
  | base => exact le_rfl
  | succ d _ ih => exact (laterQuote ok ha hd flag hr).trans (ih (by omega))

def spotLag (B j m : ℕ) := j+1-B + if 1 < m then 1 else 0

theorem spotDepth {xs : List (Mark (Fin n))} (lo : 36 ≤ B) (hj : B ≤ j) (stop : j < 44)
    (h : repair k r b j xs) {m : Mark (Fin n)} (hm : m ∈ xs) :
    spotLag B j xs.length ≤ j+1-B+m.i ∧ j+1-B+m.i ≤ 9 := by
  have u := (halfSmall h hm).1
  unfold spotLag
  split
  · by_cases z : m.i = 0
    · have := (halfOrigin h hm z).1
      omega
    omega
  omega

local instance : DecidableEq Role := Classical.typeDecidableEq _
set_option synthInstance.maxHeartbeats 140000

theorem markerBound (ok : Rates R) (ha : a ≤ 8) (flag : Bool)
    (hr : flag = true → 2 ≤ q ∧ q ≤ 28) (bs : List Bool) (y : ℤ)
    (le : l ≤ j+1-B+d) (hd : j+1-B+d ≤ 9) :
    (∑ v ∈ markerMenu B bs j d y, unitFee (rates R a q 0) flag v) ≤
      quoteAt (rates R a q 0) flag l := by
  let p := rates R a q 0
  have nn : 0 ≤ quoteAt p flag (j+1-B+d) := by unfold quoteAt;split <;> positivity
  refine le_trans ?_ (decreasing ok ha flag hr le hd)
  refine le_trans ?_ (mul_le_of_le_one_right nn (menuSum B bs j d y))
  rw [mul_sum]
  apply le_of_eq
  apply sum_congr rfl
  intro v hv
  obtain ⟨bits,_,rfl⟩ := mem_image.mp hv
  change quoteAt p flag (j+1-B+d) / 2^bits.length = quoteAt p flag (j+1-B+d) * (1/2^bits.length)
  ring

#print axioms spotDepth
#print axioms markerBound
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
