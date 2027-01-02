import Uniform2754HighSourceOrbitExposure
import Uniform2754HighSourceOrbitBoundary
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Finset Contacts Batch
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
section
open _root_.Alias29.Digest (Ticket)
theorem tripleSum (f : List Cover.Tile → ℚ) :
    (∑ g ∈ Cover.triples.toFinset,f g) = collect 0 (fun s => f (stones s)) := by
  rw [show Cover.triples.toFinset={stones .full,stones .left,stones .right} by decide,
    sum_insert (by decide),sum_insert (by decide),sum_singleton]
  rfl

variable (k : Fin 3) (i : ℕ) {n : ℕ} (hn : 3 ≤ n) (hi : i<44)
    (y : Ticket)

def folded (x : Bucket 3) :=
  collect 0 (fun s => avg (fun b => due s k y i hn hi b x))

theorem fullCost :
    (∑ g ∈ Cover.triples.toFinset,roleQuote k y i n hi g) =
    (n.descFactorial 3:ℚ)*avg (folded k i hn hi y) := by
  have h (s : Shape) : roleQuote k y i n hi (stones s) =
      (n.descFactorial 3:ℚ)*avg (fun x => avg (fun b => due s k y i hn hi b x)) := by
    rw [costEq s k y i hn hi,Paired.swapAvg]
  rw [tripleSum]
  unfold folded collect
  simp only [if_true,h]
  rw [avgPlus,avgPlus,mul_add,mul_add]

theorem physicalThree {h : ℕ} (hh : h≤11) (lo : 2≤h) :
    occurrenceCost (selectedThree i h hh) k n ≤ Load.unitCap k *
      avg (fun target => (n.descFactorial 3:ℚ)*avg (folded k i hn hi target)) := by
  refine (canonicalThree k i hi hh lo).trans_eq ?_
  apply congrArg (Load.unitCap k * ·)
  exact congrArg avg (funext fun target => fullCost k i hn hi target)
#print axioms physicalThree
end

section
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

open _root_.Alias29.Digest (Ticket)
variable {s : Shape} {k : Fin 3} {y : Ticket} {i n lag : ℕ} {hn : 3 ≤ n} {hi : i<44}

def supplied (o : Owners (tight s (firstFrame k y i) k (i+1)) lag)
    (c : Choices s (firstFrame k y i) k (i+1) lag (layout o.labels))
    (D : Claim c n) (b : Bucket n) (r : ℚ) :=
  ∀ g,sortedBy o.labels g → ∃ a : Fin c.count, r ≤ D g a b ∧
    c.P=tight s (firstFrame k y i) k (i+1) ∧ c.L a=o.plans ∘ order g ∧ ∀ z,o.test g z → c.A a z

theorem suppliedCover (o : Owners (tight s (firstFrame k y i) k (i+1)) lag)
    (c : Choices s (firstFrame k y i) k (i+1) lag (layout o.labels))
    (D : Claim c n) (x : Bucket 3) (b : Bucket n) (r : ℚ)
    (hit : 0 < due s k y i hn hi b x) (a : contacts o x) (p : supplied o c D b r) :
    coveredBy c D x b r := by
  obtain ⟨_,g,hg⟩ := arrange o.labels
  right
  refine ⟨g,?_⟩
  intro h m
  obtain ⟨j,pay,p0,u,w⟩ := p h (sortedOrbit hg m)
  refine ⟨j,pay,?_⟩
  rw [p0,u]
  have q := o.book h x (physicalStops o x b hit a)
  exact ⟨q.1,w _ q.2⟩

variable (s : Shape) (k : Fin 3) (y : Ticket) (i : ℕ) {n : ℕ} (hn : 3 ≤ n) (hi : i<44)
    (u : Joint.Query) (C : Programs (firstFrame k y i) k (i+1) u)
    (D : Demands u C n)

abbrev Parts := ℕ → ℕ → Weights → ℚ
def routed (x : Bucket 3) (b : Bucket n) (v : Parts) :=
  due s k y i hn hi b x ≤ ∑ a ∈ range (u.total+1),∑ d ∈ range (u.total-a+1),
    ∑ e ∈ Joint.terms.toFinset,v a d e

def availableRoutes (x : Bucket 3) (b : Bucket n) (v : Parts) :=
  ∀ a d,a+d ≤ u.total → ∀ e,e ∈ Joint.terms → 0 < v a d e →
    ∃ o : Owners (tight s (firstFrame k y i) k (i+1)) u.lag,
      e=layout o.labels ∧ contacts o x ∧
      supplied o (C a d s (layout o.labels)) (D a d s (layout o.labels)) b (v a d e)

theorem routeBound (x : Bucket 3) (b : Bucket n)
    (pos : ∀ a d e g j,0 ≤ D a d s e g j b)
    (cover : 0 < due s k y i hn hi b x →
      ∃ v,routed s k y i hn hi u x b v ∧ availableRoutes s k y i u C D x b v) :
    due s k y i hn hi b x ≤ invoices u C D x s b := by
  by_cases h : 0 < due s k y i hn hi b x
  · obtain ⟨v,hv,good⟩ := cover h
    apply le_trans hv
    unfold invoices
    apply sum_le_sum
    intro a ha
    apply sum_le_sum
    intro d hd
    apply sum_le_sum
    intro e he
    rw [mem_range] at ha hd
    have m := List.mem_toFinset.mp he
    apply requestBound _ m _ _ _ (pos a d e)
    by_cases p : 0 < v a d e
    · obtain ⟨o,rfl,z,q⟩ := good a d (by omega) e m p
      exact suppliedCover o _ _ x b _ h z q
    exact Or.inl (le_of_not_gt p)
  exact (le_of_not_gt h).trans (sum_nonneg fun a _ => sum_nonneg fun d _ =>
    sum_nonneg fun e _ => requestNN _ _ x b (pos a d e))
#print axioms routeBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
