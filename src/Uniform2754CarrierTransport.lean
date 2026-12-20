import Uniform2754CarrierMoments
import Uniform2754CarrierPackedRoll

/-! Transport the cleared natural-number kernel to rational reuse weights. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.Moments
open Polynomial Finset _root_.Uniform2754.CarrierPacked
noncomputable section
set_option maxHeartbeats 1800000

def substY (y : ℚ) : Polynomial ℕ →+* ℚ :=
  eval₂RingHom (Nat.castRingHom ℚ) y

def specialize (y : ℚ) : Bi →+* Polynomial ℚ :=
  mapRingHom (substY y)

theorem cleared (p : Census) (y : ℚ) :
    specialize y (_root_.Uniform2754.CarrierPacked.moments p.a p.b p.c p.d) =
      C ((3:ℚ)^(p.a+p.b+p.c+p.d)) * two p y := by
  have cy : specialize y (C Polynomial.X) = C y := by
    simp [specialize,substY]
  have cx : specialize y Polynomial.X = Polynomial.X := by simp [specialize]
  simp only [_root_.Uniform2754.CarrierPacked.moments,map_mul,map_add,map_pow,map_ofNat,cy,cx,two,pow_add]
  have e : (3:ℚ[X]) + 3 * C y = 3 * C (1+y) := by rw [map_add,map_one]; ring
  have f : (3:ℚ[X]) + 3 * Polynomial.X + 3 * C y = 3 * (Polynomial.X+C (1+y)) := by rw [map_add,map_one]; ring
  have dy : (3:ℚ[X]) * C (1+y/3) = 3+C y := by
    have z : (3:ℚ)*(1+y/3)=3+y := by ring
    simpa only [map_add,map_mul,map_one,map_ofNat] using congrArg (C : ℚ → ℚ[X]) z
  have dx : (3:ℚ[X]) * C (1/3:ℚ) = 1 := by
    have z : (3:ℚ)*(1/3)=1 := by norm_num
    simpa only [map_add,map_mul,map_one,map_ofNat] using congrArg (C : ℚ → ℚ[X]) z
  have g : (3:ℚ[X]) + 3 * Polynomial.X + C y = 3 * (Polynomial.X+C (1+y/3)) := by
    rw [mul_add,dy]
    ring
  have r : (3:ℚ[X]) + Polynomial.X + C y = 3 * (C (1/3:ℚ)*Polynomial.X+C (1+y/3)) := by
    rw [mul_add,← mul_assoc,dx,dy]
    ring
  rw [r,g,f,e]
  simp only [mul_pow,map_add,map_one]
  ring


def fiber (S : Finset Census) (m : Census → ℕ) : Bi :=
  ∑ p ∈ S, C (C (m p)) * _root_.Uniform2754.CarrierPacked.moments p.a p.b p.c p.d

theorem fiber_eq (S : Finset Census) (m : Census → ℕ) (T : Table) (A y : ℚ)
    (scale : ∀ p ∈ S, (m p : ℚ)*3^(p.a+p.b+p.c+p.d) = A*T p) :
    specialize y (fiber S m) = C A * (∑ p ∈ S, C (T p) * two p y) := by
  rw [fiber,map_sum,mul_sum]
  refine sum_congr rfl fun p hp => ?_
  have h : specialize y (C (C (m p))) = C (m p : ℚ) := by
    simp [specialize,substY]
  rw [map_mul,h,cleared,← mul_assoc,← map_mul,scale p hp,map_mul,mul_assoc]

theorem transport (S : Finset Census) (T : Table) (w : Block) (y : ℚ) (f : ℕ → ℚ)
    (H : ℕ) (bound : ∀ p ∈ S, demand p ≤ H)
    (P : Bi) (weights : ℕ → Polynomial ℕ) (A B : ℚ)
    (hp : specialize y P = C A * (∑ p ∈ S, C (T p) * two p y))
    (hw : ∀ t ∈ range (H+1), substY y (weights t) =
      B * (f t * (1+y)^(w.marks-w.early) * (t.factorial : ℚ))) :
    substY y (_root_.Uniform2754.CarrierPacked.roll H P weights) =
      A * B * ∑ p ∈ S, T p * ∑ j ∈ range (p.b+1), ∑ l ∈ range (p.c+p.d+1),
        reuse p.b p.c p.d j l * f (j+l) * one (changed false w p j l) y := by
  rw [← aggregate S T w y f H bound,_root_.Uniform2754.CarrierPacked.roll,map_sum,mul_sum]
  refine sum_congr rfl fun t ht => ?_
  have h : substY y (P.coeff t) = (specialize y P).coeff t := by
    simp [specialize]
  rw [map_mul,h,hp,coeff_C_mul,hw t ht]
  ring

#print axioms transport

#print axioms cleared
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.Moments
