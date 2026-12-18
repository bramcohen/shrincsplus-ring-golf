import Uniform2754HighSourceOrbitReceipts
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000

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
