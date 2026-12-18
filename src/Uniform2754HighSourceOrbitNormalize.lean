import Uniform2754HighSourceOrbitRealization
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000

variable {s : Shape} {f : FrameOf} {k : Fin 3} {t lag n : ℕ} {e : Weights}
    (c : Choices s f k t lag e)

def normalize : Choices s f k t lag e :=
  {c with w := fun j => c.w j / prior c.P, nn := fun j => div_nonneg (c.nn j) (positive c.P)}

def futureSum := ∑ a,c.w a * continuationFee (c.L a) (c.A a)

theorem normalizeBound : (normalize c).remaining ≤ futureSum c := by
  change prior c.P * (∑ a,(c.w a / prior c.P) * continuationFee (c.L a) (c.A a)) ≤ _
  unfold futureSum
  rw [mul_sum]
  apply sum_le_sum
  intro a _
  rcases (positive c.P).eq_or_lt with z|z
  · rw [←z,zero_mul]
    exact mul_nonneg (c.nn a) (probNN _)
  rw [←mul_assoc,mul_div_cancel₀ _ z.ne']

theorem probWitness {X : Type} [Fintype X] (p : X → Prop) (x : X) (h : p x) :
    0 < probability p := by
  letI : Nonempty X := ⟨x⟩
  unfold probability avg
  apply div_pos _ (by positivity)
  apply sum_pos' _ ⟨x,mem_univ _,by simp [Masks.ind,h]⟩
  intro y _
  unfold Masks.ind
  split <;> norm_num

theorem priorLive (a : Fin c.count) (g : Fin 6) (x : Bucket 3)
    (h : booked c.P (c.L a) (c.A a) g x) : 0 < prior c.P := by
  have p (j : Fin 3) : prep c.P (realSeat j) (x j) := by
    have u := h.1 ((shuffle g).symm j)
    rw [show order g ((shuffle g).symm j)=j from (shuffle g).apply_symm_apply j] at u
    cases q : (c.L a ((shuffle g).symm j)).stop with
    | none => rw [q] at u;exact u
    | some z =>
      obtain ⟨d,r⟩ := z
      rw [q] at u
      exact u.1
  exact mul_pos (mul_pos (probWitness c.P.A (x 0) (p 0)) (probWitness c.P.B (x 1) (p 1)))
    (probWitness c.P.C (x 2) (p 2))

def maskClaim (x : Bucket 3) (D : Claim c n) : Claim (normalize c) n :=
  fun g a b => if booked c.P (c.L a) (c.A a) g x then D g a b else 0

theorem scaledBudget (x : Bucket 3) (D : Claim c n) (q : ℚ) (low : 0≤q)
    (bound : ∀ g a,booked c.P (c.L a) (c.A a) g x →
      prior c.P * avg (D g a) ≤ q*c.w a) :
    available (normalize c) (maskClaim c x D) q := by
  intro g a
  unfold maskClaim
  by_cases h : booked c.P (c.L a) (c.A a) g x
  · simp only [if_pos h]
    change avg (D g a) ≤ q*(c.w a/prior c.P)
    rw [←mul_div_assoc,le_div_iff₀ (priorLive c a g x h),mul_comm]
    exact bound g a h
  simp only [if_neg h,avgConst]
  exact mul_nonneg low ((normalize c).nn a)
#print axioms normalizeBound
#print axioms scaledBudget
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
