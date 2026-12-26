import TopChildGrid
import LazyPairCounts
import Uniform2752JoinPrice

/-! Apply the HT3 child grids to the same ordered pair counts and
independent product as JoinPrice. Combine the first seven joins under
the keygen rate. All seven moduli in this product are powers of two. -/

namespace Uniform2752.Top.Child
open RootRead Reuse Finset BigOperators ShrincsGolfCandidate.Match
open JoinPrice (Labels Fits calls)
set_option autoImplicit false
noncomputable section

variable {m C q : ℕ} [NeZero m]

private def ordered (C m : ℕ) : Tape C (Fin m) ≃ Labels m (C+C) :=
  (Equiv.sumArrowEquivProdArrow _ _ _).trans
    (Equiv.prodCongr ((finCongr (by omega)).arrowCongr (Equiv.refl _))
      ((finCongr (by omega)).arrowCongr (Equiv.refl _)))

private theorem same_reads (h : Tape C (Fin m)) (t : ℕ) :
    Pair.used (C+C) t (ordered C m h) = reach h t := by
  let p := ordered C m h
  have l : List.ofFn p.1 = left h := by
    apply List.ext_getElem (by simp [left]; omega)
    intro i hi _
    simp only [List.length_ofFn] at hi
    have hi' : i < C := by omega
    simp [ordered, p, left, Reuse.row, hi']
  have r : List.ofFn p.2 = right h := by
    apply List.ext_getElem (by simp [right]; omega)
    intro i hi _
    simp only [List.length_ofFn] at hi
    have hi' : i < C := by omega
    simp [ordered, p, right, Reuse.row, hi']
  have eq := LazyPair.tau_eq_used (N := C+C) id p t
  rw [l, r] at eq
  exact eq.symm

theorem Paid.used (paid : Paid m C q) (hc : 0 < C) (t : ℕ) :
    (𝔼 p : Labels m (C+C), z^(2 * Pair.used (C+C) t p)) ≤ z^(q+t) := by
  rw [← ex_equiv (ordered C m)]
  simp_rw [same_reads]
  exact paid.moment hc t

/-- One read pays for the entry, and one pays the marginal charge on the
child that was asked for it. The constant parts can be different. -/
theorem Paid.join (paid : Paid m C q) (hc : 0 < C)
    {L R : Type} [Fintype L] [Fintype R] {a b : ℕ}
    {f : ℕ → L → ℕ} {g : ℕ → R → ℕ}
    (hf : Fits z f C (a+·)) (hg : Fits z g C (b+·)) (t : ℕ) :
    (𝔼 p : Labels m (C+C) × L × R, z ^ calls f g t p) ≤ z^(a+b+q+t) := by
  refine (JoinPrice.separate (N := C+C) RootRead.one_le
    (by rwa [show (C+C+1)/2 = C by omega] : Fits z f _ (a+·))
    (by rwa [show (C+C)/2 = C by omega] : Fits z g _ (b+·)) t).trans ?_
  have e (s : ℕ) : JoinPrice.bill (a+·) (b+·) s = a+b+2*s := by
    simp only [JoinPrice.bill]
    omega
  simp_rw [e, pow_add z (a+b), ← mul_expect]
  rw [add_assoc (a+b), pow_add z (a+b)]
  exact mul_le_mul_of_nonneg_left (paid.used hc t) (pow_nonneg (zero_le_one.trans RootRead.one_le) _)

/-- Independent tapes for rows 4..7 and 2..3 respectively. The units
mark the boundary, where we charge one block per requested entry. -/
abbrev Lower := Labels 128 (543+543) × Unit × Unit
abbrev Upper := Labels 256 (1492+1492) × Lower × Lower

def request (t : ℕ) (_ : Unit) := t
def lower : ℕ → Lower → ℕ := calls request request
def upper : ℕ → Upper → ℕ := calls lower lower

theorem lower_price : Fits z lower 1492 (526+·) := by
  have h : Fits z request 543 (0+·) := by
    intro t _
    simp [request]
  exact fun t _ => row128.join (by decide) h h t

theorem upper_price : Fits z upper size (2105+·) :=
  fun t _ => row256.join (by decide) lower_price lower_price t

/-- Seven joins and one block per request sent to positions 8 through
15. Reserve the remaining 7,300 as a constant in the exponent. -/
def charge (s : ℕ) (x y : Upper) :=
  s + 7300 + upper ((s+1)/2) x + upper (s/2) y

theorem children (s : ℕ) (hs : s ≤ 2*size) :
    (𝔼 x, 𝔼 y, z ^ charge s x y) ≤ z ^ (s + (11510+s)) := by
  have hz := zero_le_one.trans RootRead.one_le
  have l := upper_price ((s+1)/2) (by omega)
  have r := upper_price (s/2) (by omega)
  have pay : s + (11510+s) = (s+7300) + (2105+(s+1)/2) + (2105+s/2) := by omega
  have costs (x y : Upper) : z ^ charge s x y =
      z^(s+7300) * z ^ upper ((s+1)/2) x * z ^ upper (s/2) y := by
    unfold charge
    rw [pow_add, pow_add]
  simp only [costs, ← mul_expect, ← expect_mul]
  rw [pay, pow_add z _ (2105+s/2), pow_add z (s+7300) (2105+(s+1)/2)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left l (pow_nonneg hz _)) r
    (expect_nonneg fun _ _ => pow_nonneg hz _) (by positivity)

theorem seven_price :
    (𝔼 p : RootRead.Lists, 𝔼 x, 𝔼 y, z ^ charge (used p) x y) ≤ (target:ℝ)/scale :=
  (ex_le_ex (fun p => children (used p) (bounded p))).trans with_premium

#print axioms Paid.used
#print axioms Paid.join
#print axioms lower_price
#print axioms upper_price
#print axioms children
#print axioms seven_price

end
end Uniform2752.Top.Child
