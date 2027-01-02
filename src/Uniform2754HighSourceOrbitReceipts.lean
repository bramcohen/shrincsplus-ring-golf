import Uniform2754HighSourceOrbitExposure
import Uniform2754HighSourceOrbitSelected
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Finset Contacts Batch
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
section
variable {s : Shape} {f : FrameOf} {k : Fin 3} {t lag n : ℕ} {e : Weights}
    (c : Choices s f k t lag e)

abbrev Claim (n : ℕ) := Fin 6 → Fin c.count → Bucket n → ℚ

def request (D : Claim c n) (x : Bucket 3) (b : Bucket n) :=
  (∑ g,∑ a,D g a b * Masks.ind (booked c.P (c.L a) (c.A a) g x)) / copies e

def available (D : Claim c n) (q : ℚ) :=
  ∀ g a, avg (D g a) ≤ q * c.w a

def coveredBy (D : Claim c n) (x : Bucket 3) (b : Bucket n) (r : ℚ) :=
  r ≤ 0 ∨ ∃ g : Fin 6,∀ h ∈ orbit e g,∃ a : Fin c.count,
    r ≤ D h a b ∧ booked c.P (c.L a) (c.A a) h x

theorem requestNN (D : Claim c n) (x : Bucket 3) (b : Bucket n)
    (pos : ∀ g a,0 ≤ D g a b) : 0 ≤ request c D x b := by
  apply div_nonneg _ (by positivity)
  refine sum_nonneg fun g _ => sum_nonneg fun a _ => mul_nonneg (pos g a) ?_
  unfold Masks.ind
  split <;> norm_num

theorem requestBound (he : e ∈ Joint.terms) (D : Claim c n) (x : Bucket 3)
    (b : Bucket n) (pos : ∀ g a,0 ≤ D g a b) (r : ℚ)
    (h : coveredBy c D x b r) : r ≤ request c D x b := by
  rcases h with l|⟨g,m⟩
  · exact l.trans (requestNN c D x b pos)
  have u (j : Fin 6) (a : Fin c.count) :
      0 ≤ D j a b * Masks.ind (booked c.P (c.L a) (c.A a) j x) := by
    apply mul_nonneg (pos j a)
    unfold Masks.ind
    split <;> norm_num
  apply (le_div_iff₀ (by exact_mod_cast copiesPos e : (0:ℚ)<copies e)).mpr
  rw [mul_comm,←orbitSize e he g,←nsmul_eq_mul,←sum_const]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (orbit e g))
    (fun j _ _ => sum_nonneg fun a _ => u j a))
  apply sum_le_sum
  intro j hj
  obtain ⟨a,v,z⟩ := m j hj
  refine le_trans ?_ (single_le_sum (fun w _ => u j w) (mem_univ a))
  simpa only [Masks.ind,if_pos z,mul_one] using v

theorem requestAvg (D : Claim c n) (x : Bucket 3) (q : ℚ)
    (h : available c D q) : avg (request c D x) ≤ q*payout c x := by
  have div {X : Type} [Fintype X] (v : X → ℚ) (d : ℚ) :
      avg (fun y => v y/d) = avg v / d := by unfold avg;rw [←sum_div,div_right_comm]
  have prod {X : Type} [Fintype X] (v : X → ℚ) (d : ℚ) :
      avg (fun y => v y*d) = avg v * d := by unfold avg; rw [←sum_mul,div_mul_eq_mul_div]
  unfold request payout
  rw [div,←mul_div_assoc,avgSeries,mul_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro g _
  rw [avgSeries,mul_sum]
  apply sum_le_sum
  intro a _
  unfold offer
  rw [prod,←mul_assoc]
  apply mul_le_mul_of_nonneg_right (h g a)
  unfold Masks.ind
  split <;> norm_num
#print axioms requestBound
#print axioms requestAvg
end

variable {f : FrameOf} {k : Fin 3} {t n : ℕ} (u : Joint.Query) (p : ℕ → ℚ)
    (C : Programs f k t u)

abbrev Demands (n : ℕ) := ∀ a d s e, Claim (C a d s e) n

def invoices (D : Demands u C n) (x : Bucket 3) (s : Shape) (b : Bucket n) :=
  ∑ a ∈ range (u.total+1), ∑ d ∈ range (u.total-a+1), ∑ e ∈ Joint.terms.toFinset,
    request (C a d s e) (D a d s e) x b

def reserve (x : Bucket 3) (s : Shape) :=
  ∑ a ∈ range (u.total+1), p (a+u.extra) * ∑ d ∈ range (u.total-a+1),
    dated u a d * ∑ e ∈ Joint.terms.toFinset,payout (C a d s e) x

def charged (D : Demands u C n) :=
  ∀ a d,a+d ≤ u.total → ∀ s e,e ∈ Joint.terms →
    available (C a d s e) (D a d s e) (p (a+u.extra)*dated u a d)

theorem invoiceBound (D : Demands u C n) (h : charged u p C D) (x : Bucket 3) (s : Shape) :
    avg (invoices u C D x s) ≤ reserve u p C x s := by
  unfold invoices reserve
  rw [avgFinite]
  apply sum_le_sum
  intro a ha
  rw [avgFinite,mul_sum]
  apply sum_le_sum
  intro d hd
  rw [avgFinite,←mul_assoc,mul_sum]
  apply sum_le_sum
  intro e he
  rw [mem_range] at ha hd
  exact requestAvg _ _ x _ (h a d (by omega) s e (List.mem_toFinset.mp he))

theorem reserves (x : Bucket 3) (age : u.floorAge=0) :
    collect 0 (reserve u p C x)=disburse u p C x := by
  unfold collect reserve disburse fee
  simp only [collect,age,if_true,mul_add,sum_add_distrib]

theorem receipt (D : Demands u C n) (h : charged u p C D) (x : Bucket 3)
    (age : u.floorAge=0) (w : Shape → Bucket n → ℚ)
    (covered : ∀ s b,w s b ≤ invoices u C D x s b) :
    collect 0 (fun s => avg (w s)) ≤ disburse u p C x := by
  have z (s) : avg (w s) ≤ reserve u p C x s :=
    (avgMono (covered s)).trans (invoiceBound u p C D h x s)
  rw [←reserves u p C x age]
  exact add_le_add (z .full) (add_le_add (z .left) (z .right))
#print axioms receipt
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
