import Uniform2754HighSourceOrbitFirstRoleProjection
import Uniform2754IncompleteRowsSound
import Uniform2754IncompleteBooks
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
variable {k : Fin 3} {r x : Ticket}

variable {a : ℕ}
namespace Invoice
open _root_.Uniform2754.IncompleteRows _root_.Uniform2754.IncompletePhase
def value (x : Dy) : ℚ := x.1 / 2^x.2

theorem one : value done = 1 := by simp [value, done]

theorem product (x y : Dy) : value (dmul x y) = value x * value y := by
  simp [value,dmul,pow_add,div_mul_div_comm]

theorem least (x y : Dy) : value (dmin x y) = min (value x) (value y) := by
  have eq : dle x y = true ↔ value x ≤ value y := by
    simp only [dle, decide_eq_true_eq, value, div_le_div_iff₀ (by positivity : (0:ℚ)<2^x.2)
      (by positivity : (0:ℚ)<2^y.2)]
    norm_cast
  unfold dmin
  split
  · exact (min_eq_left (eq.mp ‹_›)).symm
  · exact (min_eq_right (le_of_not_ge (mt eq.mpr ‹_›))).symm

variable (W : Windows)
def quoteSites (n a t : ℕ) := Wave.window n (W.counts n) (46-(t+1)) (2^(t+1-a)) + n

theorem placesCap (p : Tapes (Fin n)) (s : Site) (a : ℕ) (ht : t<44)
    (lo : 4 ≤ n) (hi : n≤28) : (places p s a t).card ≤ quoteSites W n a t := by
  obtain ⟨_,bill⟩ := W.checked n lo hi
  have z := Wave.Cyclic.spanFirst p ⟨s,false⟩ (Reentry.Ordinary2754.forecast n (by omega) hi).limits
    bill (46-(t+1)) (by omega) (t+1-a) 0 (2^(t+1-a))
  rw [show 46-(46-(t+1))=t+1 by omega] at z
  simp only [Nat.cast_pow,Nat.cast_ofNat] at z
  refine (card_union_le _ _).trans (Nat.add_le_add z (card_image_le.trans ?_))
  simp

theorem stepBound (b : Bucket n) {H : Ticket → Prop} (v : Exposed k a H)
    (earlier : a≤t) (ht : t<44) (lo : 4 ≤ n) (hi : n≤28) :
    probability (fun x => H x ∧ Event.valid k b x t) ≤
    probability H * (quoteSites W n a t / 2^(min 11 (t+1-a))) := by
  let w := (quoteSites W n a t:ℚ)/2^(min 11 (t+1-a))
  rw [←atPinSum k _ a,←atPinSum k H a,sum_mul]
  refine sum_le_sum fun s _ => ?_
  let P := fun x => H x ∧ (Event.path k x).site a=s
  let D := places (Event.tapes k b) s a t
  have m := v.both (exposedSite k (by omega : a≤46) s)
  let u := probability P * (1/2^(min 11 (t+1-a)))
  refine le_trans (bucketUnion _ D (fun y x => P x ∧ Sibling (Event.path k x) t=y)
    (fun _ => u) ?_ (fun y _ => alternatePin m earlier (by omega) y)) ?_
  · intro x e
    exact ⟨_,validPlace earlier ht s e.2 e.1.2,⟨e.1.1,e.2⟩,rfl⟩
  rw [sum_const,nsmul_eq_mul]
  have z : 0 ≤ u := mul_nonneg (probNN _) (by positivity)
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (placesCap W _ s a ht lo hi)) z).trans ?_
  change (quoteSites W n a t:ℚ) * (probability P * _) ≤ probability P * _
  exact le_of_eq (by ring)

theorem probeBound (b : Bucket n) {H : Ticket → Prop} (v : Exposed k a H)
    (earlier : a≤t) (ht : t<44) (lo : 4 ≤ n) (hi : n≤28) :
    probability (fun x => H x ∧ Event.valid k b x t) ≤
    probability H * value (probe W n (t+1) (t+1-a)) := by
  have trivialBound : probability (fun x => H x ∧ Event.valid k b x t) ≤ probability H :=
    probMono fun _ e => e.1
  unfold _root_.Uniform2754.IncompleteRows.probe
  split
  · rename_i short
    rw [least,one,mul_min_of_nonneg _ _ (probNN _),mul_one]
    refine le_min trivialBound ?_
    have z := stepBound W b v earlier ht lo hi
    rw [min_eq_right short,quoteSites,Nat.add_comm] at z
    exact z
  rw [one,mul_one]
  exact trivialBound

#print axioms probeBound
end Invoice
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
