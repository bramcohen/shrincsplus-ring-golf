import WordGate
namespace Short2755.Primary.Trio.Track.Block
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000

abbrev Signs := Fin 4 → Bool
def test (u : Vec) (b : Signs) (v : Vec) :=
  ∀ d, v d < u d + if b d then 1 else 0
def parity (b : Signs) : ℚ := ∏ d, if b d then (1:ℚ) else -1
def differenceAt (F : Vec → Signs → ℚ) (u : Vec) := ∑ b, parity b * F u b

theorem allProduct {J : Type} [Fintype J] (f : J → ℚ) (p : J → Prop) [DecidablePred p] [Decidable (∀ j, p j)] :
    (∏ j, if p j then f j else 0) = if ∀ j, p j then ∏ j, f j else 0 := by
  split
  · rename_i h
    exact prod_congr rfl fun j _ => if_pos (h j)
  · rename_i h
    obtain ⟨j,k⟩ := not_forall.mp h
    exact prod_eq_zero (mem_univ j) (if_neg k)

def corner (a n : ℕ) (b : Bool) : ℚ :=
  (if b then 1 else -1) * (if n<a+(if b then 1 else 0) then 1 else 0)

theorem oneDifference (a n : ℕ) :
    (∑ b, corner a n b) = if n=a then 1 else 0 := by
  rw [Fintype.sum_bool]
  simp only [corner,if_true,Bool.false_eq_true,if_false,Nat.add_zero]
  split_ifs <;> first | omega | norm_num

theorem invertOne (u v : Vec) :
    differenceAt (fun z b => if test z b v then 1 else 0) u = if v=u then 1 else 0 := by
  have eq (b : Signs) :
      (∏ d, corner (u d) (v d) (b d)) = parity b * (if test u b v then 1 else 0) := by
    unfold corner
    rw [prod_mul_distrib]
    have a := allProduct (fun _ : Fin 4 => (1:ℚ)) (fun d => v d < u d + if b d then 1 else 0)
    simp only [prod_const_one] at a
    rw [a];unfold test parity; congr 2
  rw [differenceAt]
  simp_rw [←eq]
  rw [←Fintype.prod_sum (fun d b => corner (u d) (v d) b)]
  simp_rw [oneDifference]
  have a := allProduct (fun _ : Fin 4 => (1:ℚ)) (fun d => v d=u d)
  simpa only [prod_const_one,←funext_iff] using a

variable {A : Type} [Fintype A] (f : A → Vec) (p : A → ℚ)

def cdf (u : Vec) (b : Signs) := ∑ i, if test u b (f i) then p i else 0
def point (u : Vec) := ∑ i, if f i=u then p i else 0

theorem recover (u : Vec) : differenceAt (cdf f p) u = point f p u := by
  unfold differenceAt cdf point
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  have e := congrArg (fun z => z*p a) (invertOne u (f a))
  simp only [differenceAt,sum_mul,mul_assoc,ite_mul,one_mul,zero_mul] at e
  exact e

theorem integrate (g : Vec → ℚ) :
    (∑ i, p i*g (f i)) = ∑ u ∈ univ.image f, differenceAt (cdf f p) u * g u := by
  simp_rw [recover,point,sum_mul]
  rw [sum_comm (s:=univ.image f)]
  apply sum_congr rfl
  intro a ha
  rw [sum_eq_single (f a)]
  · rw [if_pos rfl]
  · intro u _ h
    rw [if_neg (Ne.symm h),zero_mul]
  · exact fun h => (h (mem_image_of_mem _ ha)).elim

#print axioms integrate
end
end Short2755.Primary.Trio.Track.Block
