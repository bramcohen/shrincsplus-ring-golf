import Uniform2754HighSourceOrbitNormalize
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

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
