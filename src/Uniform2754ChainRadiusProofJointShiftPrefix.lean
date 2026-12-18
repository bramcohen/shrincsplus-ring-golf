import Alias29ContactsPairCharged
import Uniform2754ChainRadiusProofRoll
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.Numeric
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000

abbrev Kernel := Bool → Bool → Window → ℕ
def scale (b k : ℕ) := (16 * radix b)^(k+1)
def portion (m : Mask) (P T : ℕ) (F : ℕ → ℕ) :=
  if m.Nonempty then 2*T*F 3 + (P-T)*F 2 else 8*T*F 0 + 4*(P-T)*F 1

theorem scaleEq (b k : ℕ) (n : Bool → ℕ) :
    commonUnit b k n = (scale b (populationSize k n):ℚ) := by
  simp only [commonUnit,scale,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,pow_succ,mul_pow]
  ring

def allocationTag (m : Mask) (P T : ℕ) (F : ℕ → ℚ) :=
  if m.Nonempty then 2*T*F 3 + ((P-T:ℕ):ℚ)*F 2 else 8*T*F 0 + 4*((P-T:ℕ):ℚ)*F 1

theorem allocationTagExact (u b k : ℕ) (n : Bool → ℕ) (m d : Mask) (i : ℕ)
    (h : i < populationSize k n + 1) (F : ℕ → ℚ) :
    allocationTag m (unitCoeff u b k n m false d i) (unitCoeff u b k n m true d i) F =
      8 * TaggedTransfer.resolve m (fun v a => unitCoeff u b k n m v d i * F a) := by
  unfold allocationTag TaggedTransfer.resolve
  rw [Nat.cast_sub (thinSmaller u b k n m d i h)]
  split <;> ring

theorem resolveTagSeries (m : Mask) (s : Finset ℕ) (Y : ℕ → Bool → ℕ → ℚ) :
    TaggedTransfer.resolve m (fun v a => ∑ i ∈ s, Y i v a) = ∑ i ∈ s, TaggedTransfer.resolve m (Y i) := by
  unfold TaggedTransfer.resolve
  split_ifs <;> simp only [←sum_div,sum_add_distrib,sum_sub_distrib]

theorem portionEq (m : Mask) (P T : ℕ) (F : ℕ → ℕ) (R : ℕ) :
    allocationTag m P T (fun a => (F a:ℚ)/R) = (portion m P T F:ℚ)/R := by
  unfold allocationTag portion
  split <;> simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] <;> ring

def endAmount (u b k : ℕ) (n : Bool → ℕ) (m d : Mask) (F : ℕ → ℕ → ℕ) :=
  ∑ s ∈ range (populationSize k n+1), portion m (unitCoeff u b k n m false d s)
    (unitCoeff u b k n m true d s) (fun a => F a s)

theorem endEq (u b k : ℕ) (n : Bool → ℕ) (m d : Mask) (F : ℕ → ℕ → ℕ) (R : ℕ) :
    TaggedTransfer.resolve m (fun v a => ticketPrice u b k n m v d (fun s => (F a s:ℚ)/R)) =
      (endAmount u b k n m d F:ℚ)/((8 * scale b (populationSize k n) * R:ℕ):ℚ) := by
  simp only [unitEq]
  rw [←TaggedTransfer.resolveDiv,resolveTagSeries m _ (fun s v a => unitCoeff u b k n m v d s * ((F a s:ℚ)/R))]
  simp only [endAmount,Nat.cast_sum,sum_div,scaleEq]
  refine sum_congr rfl fun s hs => ?_
  have eq := allocationTagExact u b k n m d s (mem_range.mp hs) (fun a => (F a s:ℚ)/R)
  rw [portionEq] at eq
  simp only [Nat.cast_mul,Nat.cast_ofNat]
  have ce := congrArg (fun x : ℚ => x / 8) eq
  rw [mul_div_cancel_left₀ _ (show (8:ℚ) ≠ 0 by norm_num)] at ce
  rw [← ce]
  ring

def sharedAmount (u b q : ℕ) (w : Window) (i j : Bool) (n : Bool → ℕ) (F : Kernel) :=
  ∑ d : Mask, endAmount u b w.k n (needMask i d) d (fun a s =>
    F (pending d) (paid j d) (fullStep w q (populationSize w.k n) s a))

def toScalar (R : ℕ) (F : Kernel) : Scalar := fun i j w => (F i j w:ℚ)/R

theorem sharedEqN (u b q : ℕ) (w : Window) (i j : Bool) (n : Bool → ℕ) (F : Kernel) (R : ℕ) :
    TaggedTransfer.sharedTag u b q w i j n (toScalar R F) = (sharedAmount u b q w i j n F:ℚ) /
      ((8 * scale b (populationSize w.k n) * R:ℕ):ℚ) := by
  simp only [TaggedTransfer.sharedTag,sharedAmount,Nat.cast_sum,sum_div]
  exact sum_congr rfl fun d _ => endEq u b w.k n (needMask i d) d
    (fun a s => F (pending d) (paid j d) (fullStep w q (populationSize w.k n) s a)) R
#print axioms sharedEqN
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.Numeric
