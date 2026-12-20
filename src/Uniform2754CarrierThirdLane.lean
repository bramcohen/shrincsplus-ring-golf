import Uniform2754CarrierThirdContract
import Uniform2754HighSourceRollingRecurrence

/-! Group the two physical reuse indices by their sum. An output slice
can restrict centers, fresh count and remaining total demand. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.TwoPool
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

def source (w : Block) (x b c : ℕ) : Census := ⟨w.survivors,x,b,c,0⟩

def slice (G : ℕ → ℕ → ℕ → Prop) (z : Census) := G z.centers z.a (z.b+z.c+z.d)

def paid (G : ℕ → ℕ → ℕ → Prop) (w : Block) (x b c r : ℕ) :=
  if w.returns ≤ r ∧ r-w.returns ≤ w.departures ∧
      G w.k (w.fresh+w.early) (w.marks-w.early+x+(b+c-r)) then
    (r.factorial : ℚ) * localFee false w r else 0

variable {R : Type*} [CommSemiring R]

def moment (A B C D : R) (z : Census) := A^z.a * B^z.b * C^z.c * D^z.d

theorem route (ι : ℚ →+* R) (A B C D : R)
    (G : ℕ → ℕ → ℕ → Prop) (Z : Finset Census) (hz : ∀ z, z ∈ Z ↔ slice G z)
    (w : Block) (x b c j l : ℕ) (hj : j ≤ b) (hl : l ≤ c) :
    (∑ z ∈ Z, ι (reuse b c 0 j l * advance false w (source w x b c) z j l) *
      moment A B C D z) =
      A^(w.fresh+w.early) * B^(w.marks-w.early+x) *
      ((b.choose j : R) * c.choose l * C^(b-j) * D^(c-l) * ι (paid G w x b c (j+l))) := by
  let z := changed false w (source w x b c) j l
  have hz' : z ∈ Z ↔ G w.k (w.fresh+w.early) (w.marks-w.early+x+(b+c-(j+l))) := by
    rw [hz]
    simp only [slice,z,changed,source,Bool.false_eq_true,if_false,add_zero]
    rw [add_assoc,show b-j+(c-l)=b+c-(j+l) by omega]
  have had : admissible w (source w x b c) j l ↔
      w.returns ≤ j+l ∧ j+l-w.returns ≤ w.departures := by
    simp [admissible,source,hj,hl]
  have re : reuse b c 0 j l = ((j+l).factorial : ℚ) * b.choose j * c.choose l := by
    simp [reuse,phi,show l < c+1 by omega]
  have off (u : Census) (hne : u ≠ z) : advance false w (source w x b c) u j l = 0 := by
    simp [advance,show changed false w (source w x b c) j l ≠ u from Ne.symm hne]
  by_cases mem : z ∈ Z
  · rw [sum_eq_single_of_mem z mem]
    · simp only [advance,had]
      have hit := hz'.mp mem
      simp only [paid,hit,and_true,re,moment,z,changed,source,Bool.false_eq_true,if_false,
        add_zero,map_mul,map_natCast]
      split <;> simp only [map_zero,map_mul,map_natCast,mul_zero,zero_mul]
      ring
    · intro u _ hne
      simp [off u hne]
  · have miss := mt hz'.mpr mem
    rw [sum_eq_zero]
    · simp [paid,miss]
    · intro u hu
      simp [off u (by rintro rfl; contradiction)]

theorem diagonal (ι : ℚ →+* R) (A B C D E : R) (hc : C = D+E)
    (G : ℕ → ℕ → ℕ → Prop) (Z : Finset Census) (hz : ∀ z, z ∈ Z ↔ slice G z)
    (w : Block) (x b c : ℕ) :
    (∑ z ∈ Z, ι (lane false w (source w x b c) z) * moment A B C D z) =
    A^(w.fresh+w.early) * B^(w.marks-w.early+x) *
    ∑ u ∈ range (b+1), ∑ r ∈ range (b-u+c+1),
      (b.choose u : R) * E^u * (b-u+c).choose r * D^(b-u+c-r) *
        ι (paid G w x b c r) := by
  rw [← _root_.Uniform2754.CarrierThird.split_weight C D E hc b c
    (fun r => ι (paid G w x b c r))]
  simp only [lane,map_sum,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_comm]
  refine sum_congr rfl fun l hl => ?_
  exact route ι A B C D G Z hz w x b c j l
    (Nat.le_of_lt_succ (mem_range.mp hj)) (Nat.le_of_lt_succ (mem_range.mp hl))

#print axioms diagonal

end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.TwoPool
