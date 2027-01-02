import Uniform2754HighSourceOrbitRealization
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
section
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

variable {s : Shape} {f : FrameOf} {k : Fin 3} {t lag n : ℕ} {e : Weights}
    (c : Choices s f k t lag e)

theorem keepRequest (x : Bucket 3) (D : Claim c n) (b : Bucket n) :
    request (normalize c) (maskClaim c x D) x b = request c D x b := by
  unfold request
  apply congrArg (· / (copies e:ℚ))
  apply sum_congr rfl
  intro g _
  apply sum_congr rfl
  intro a _
  change maskClaim c x D g a b * Masks.ind (booked c.P (c.L a) (c.A a) g x) = _
  unfold maskClaim Masks.ind
  split <;> simp

variable (u : Joint.Query) (p : ℕ → ℚ) (C : Programs f k t u)

def adjusted : Programs f k t u := fun a d s e => normalize (C a d s e)
def restricted (x : Bucket 3) (D : Demands u C n) : Demands u (adjusted u C) n :=
  fun a d s e => maskClaim (C a d s e) x (D a d s e)
theorem invoicesEq (x : Bucket 3) (D : Demands u C n) (s : Shape) :
    invoices u (adjusted u C) (restricted u C x D) x s = invoices u C D x s := by
  funext b
  unfold invoices adjusted restricted
  exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => sum_congr rfl
    (fun _ _ => keepRequest _ _ _ _)))

def actualFees (D : Demands u C n) (x : Bucket 3) :=
  ∀ a d,a+d≤u.total → ∀ s e,e ∈ Joint.terms → ∀ g j,
    booked (C a d s e).P ((C a d s e).L j) ((C a d s e).A j) g x →
    (n.descFactorial 3:ℚ) * (prior (C a d s e).P * avg (D a d s e g j)) ≤
      p (a+u.extra) * dated u a d * (C a d s e).w j

def perTriple (n : ℕ) (p : ℕ → ℚ) (i : ℕ) := p i / n.descFactorial 3

theorem normalizeFees (hn : 3≤n) (pp : ∀ i,0≤p i) (x : Bucket 3) (D : Demands u C n)
    (h : actualFees u p C D x) :
    charged u (perTriple n p) (adjusted u C) (restricted u C x D) := by
  intro a d m s e he
  apply scaledBudget (C a d s e) x (D a d s e) _
    (mul_nonneg (div_nonneg (pp _) (by positivity)) (datedNN u a d))
  intro g j z
  have l : (0:ℚ)<n.descFactorial 3 := by
    exact_mod_cast Nat.descFactorial_pos.mpr hn
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ l,mul_comm]
  exact h a d m s e he g j z

theorem controlFees (P : Joint.Grid)
    (h : ∀ a d, a+d≤u.total → ∀ s e,e ∈ Joint.terms.toFinset → (s=.full ∨ u.floorAge=0) →
      futureSum (C a d s e) ≤ shifted P u.grant a d e) : controlled u (adjusted u C) P :=
  fun a d m s e z b => (normalizeBound (C a d s e)).trans (h a d m s e z b)

theorem scoreDiv (hn : 3≤n) (P : Joint.Grid) :
    (n.descFactorial 3:ℚ)*score u (perTriple n p) P = score u p P := by
  have l : (0:ℚ)<n.descFactorial 3 := by exact_mod_cast Nat.descFactorial_pos.mpr hn
  unfold score perTriple
  rw [mul_sum]
  apply sum_congr rfl
  intro a _
  rw [←mul_assoc,mul_div_cancel₀ _ l.ne']
#print axioms invoicesEq
#print axioms normalizeFees
#print axioms scoreDiv
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
