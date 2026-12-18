import TrioGrid
namespace Short2755.Primary.TrioCross
open Shared Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset RootIndividual
open Trio (cost chosen)
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 14000

theorem capChosen {m s z : ℚ} (hm : 0 ≤ m) (hz : 0 ≤ z) :
    chosen m s z * s ≤ 2*d .equal*m := by
  have hd := (repricing .equal).1
  rcases hz.eq_or_lt with e | hp
  · subst z
    simp only [chosen,mul_zero,zero_mul]
    positivity
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [chosen,show z*(tilt (z*m) (z^2*s)*z*s)=tilt (z*m) (z^2*s)*(z^2*s) by ring]
  unfold tilt
  split
  next h => rw [one_mul]; linarith only [h]
  next h =>
    have hn : 0 < z^2*s := lt_of_le_of_lt (by positivity) (lt_of_not_ge h)
    rw [div_mul_cancel₀ _ hn.ne']
    exact le_of_eq (by ring)

theorem pay {m s z v : ℚ} (hm : 0 ≤ m) (hs : 0 ≤ s) (hz : 0 ≤ z) (hv : v ≤ z) :
    v * chosen m s z * s / (4*d .equal) ≤ Trio.cost m s z := by
  have hd := (repricing .equal).1
  have w := Trio.feasible hm hs hz
  rw [Trio.achieved]
  unfold Trio.test
  let u := chosen m s z
  have c : u*s ≤ 4*d .equal*m := (capChosen hm hz).trans
     (mul_le_mul_of_nonneg_right (by linarith only [hd]) hm)
  have r := mul_le_mul_of_nonneg_left c (sub_nonneg.mpr w.2)
  have p := mul_le_mul_of_nonneg_right hv (mul_nonneg w.1 hs)
  dsimp [u] at *
  field_simp
  linarith only [r,p]

theorem gridPair {m s x z v : ℚ} (hm : 0 ≤ m) (hs : 0 < s)
    (hx : 0 ≤ x) (hz : 0 ≤ z) (l : List Trio.Knot)
    (hv : v ≤ z * (l.map Trio.Knot.val).prod) :
    v * chosen m s (z * (l.map Trio.Knot.val).prod) * (x*m) / (4*d .equal) ≤
    (z * Trio.grid m (z*s) l 0) * (x*m/s) := by
  have h := pay hm hs.le (mul_nonneg hz (Trio.prodNN l)) hv
  have j := Trio.enclose hm (mul_nonneg hz hs.le) l 0
  unfold Trio.norm at j
  rw [pow_zero,one_mul] at j
  have e := (Trio.scaled hm hs.le (mul_nonneg hz (Trio.prodNN l)))
  rw [mul_assoc z,mul_assoc z (l.map Trio.Knot.val).prod s,mul_left_comm z (l.map Trio.Knot.val).prod s] at e
  rw [e] at h
  have r := mul_le_mul_of_nonneg_right
    (h.trans (mul_le_mul_of_nonneg_left j hz)) (div_nonneg (mul_nonneg hx hm) hs.le)
  apply le_trans _ r
  exact le_of_eq (by field_simp)
#print axioms gridPair
end
end Short2755.Primary.TrioCross
