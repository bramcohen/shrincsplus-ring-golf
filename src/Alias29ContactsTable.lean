import Alias29ContactsShift
namespace Short2755.Primary.RootGame.Alias29.Reentry
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000
section
open Finset Contacts
open scoped Classical
variable {H : Type} [Fintype H] [DecidableEq H]
def hasWide (r : H → Run) := ∃ j, (r j).wide=true
def useTag (detail : Bool) (r : H → Run) (j : H) :=
  if h : detail=true ∧ hasWide r then decide (j=h.2.choose) else false

theorem markCount (detail : Bool) (r : H → Run) :
    (chosen (useTag detail r)).card = if detail=true ∧ hasWide r then 1 else 0 := by
  by_cases h : detail=true ∧ hasWide r
  · have t : chosen (useTag detail r)={h.2.choose} := by
      ext j;simp [chosen,useTag,h]
    rw [t,card_singleton,if_pos h]
  · simp [chosen,useTag,h]

omit [Fintype H] in
theorem wideTag (detail : Bool) (r : H → Run) (j : H) :
    useTag detail r j=true → (r j).wide=true := by
  unfold useTag
  split
  · rename_i h
    intro e
    rw [of_decide_eq_true e]
    exact h.2.choose_spec
  simp

variable {b u : ℕ} {g : H → Stage} {r : H → Run}
  {X : Type} {p : X → Path} {key : X → Fin u} {w : Path} {S : H → Finset X} {M : H → ℚ}

theorem legalPhysical (old : ∀ j, History p key w (S j) b (M j) (g j))
    (phys : ∀ j, ∃ x ∈ S j, Models (p x) w (4*b) (r j)) (detail : Bool) :
    Legal b g r (useTag detail r) := by
  refine ⟨?_,?_,by rw [markCount];split <;> decide,wideTag detail r⟩
  · intro j d
    obtain ⟨x,hx,m⟩ := phys j
    have e := (current w b m).1.symm.trans ((old j).1 x hx)
    rw [d] at e
    exact Bool.eq_false_iff.mpr (fun v => Bool.false_ne_true (e.mpr v))
  intro j a
  obtain ⟨x,hx,m⟩ := phys j
  have o := old j
  cases e : g j <;> rw [e] at a o <;> try (simp only [Stage.age] at a; omega)
  rename_i d i wide mark
  change min 4 (b-d) = 1 at a
  have hi := o.2.2.2.1
  have c : ((r j).atSlot 0).central ≠ true :=
    fun v => Bool.false_ne_true ((o.1 x hx).mp ((current w b m).1.mpr v))
  by_contra n
  have q := (contact m (incomingRuns n c)).1
  have z := Run.span m.1 n
  have f : 4*d+i+1+(4*b+(r j).first-(4*d+i+1))=4*b+(r j).first := by omega
  rw [←f] at q
  have k := ageOrdinary _ _ (o.2.2.2.2 x hx) q
  omega

def copies (r : H → Run) (v : ℕ) := ∏ j, ((r j).atom v).copies
omit [DecidableEq H] in
theorem blankCopies (r : H → Run) : copies r 0 = if hasWide r then 0 else copies r 2 := by
  unfold copies
  by_cases h : hasWide r
  · rw [if_pos h]
    obtain ⟨j,hj⟩ := h
    exact prod_eq_zero (mem_univ j) (by rw [(copiesRatio _ false).2,if_pos hj])
  rw [if_neg h]
  refine prod_congr rfl fun j _ => ?_
  rw [(copiesRatio _ false).2,if_neg (fun h' => h ⟨j,h'⟩)]

theorem weightedCopies (detail : Bool) (r : H → Run) :
    (∏ j, ((r j).atom (boost (useTag detail r j))).copies) *
      2^(chosen (useTag detail r)).card = copies r 2 := by
  have e : 2^(chosen (useTag detail r)).card =
      ∏ j, if (r j).wide && useTag detail r j then 2 else (1:ℕ) := by
    rw [chosen,← prod_const,prod_filter]
    apply prod_congr rfl
    intro j _
    by_cases h : useTag detail r j=true
    · simp [h,wideTag detail r j h]
    simp [Bool.eq_false_iff.mpr h]
  rw [e,←prod_mul_distrib]
  exact prod_congr rfl fun j _ => (copiesRatio _ _).1

theorem splitWeight (detail : Bool) (r : H → Run) :
    (∏ j, (((r j).atom (boost (useTag detail r j))).copies : ℚ)) =
      if detail then if hasWide r then ((copies r 2:ℚ)-copies r 0)/2 else (copies r 0:ℚ)
      else (copies r 2:ℚ) := by
  have h := weightedCopies detail r
  rw [markCount] at h
  rw [← Nat.cast_prod,blankCopies]
  cases detail <;> by_cases q : hasWide r <;> simp [q] at h ⊢ <;>
    first | exact_mod_cast h | rw [eq_div_iff (by norm_num)];exact_mod_cast h
#print axioms legalPhysical
#print axioms splitWeight
end

open Finset Contacts Paths
open scoped Classical
structure Count where
  k : ℕ
  x : ℕ
  y : ℕ
  z : ℕ
  tx : ℕ
  ty : ℕ
  tz : ℕ
deriving DecidableEq,Repr

def Count.next (s : Count) (q n i hit : ℕ) : Count :=
  let rem := min s.y (q-n-s.x)
  ⟨i,n-i,s.x,rem,hit,s.tx,min s.ty rem⟩

variable {H : Type} [Fintype H] [DecidableEq H] {b u : ℕ} {g : H → Stage} {r : H → Run}
def Overlay.count (o : Overlay b g) : Count :=
  ⟨(centers g).card,(group b 1 g).card,(group b 2 g).card,o.z.card,
    (marks b 1 g).card,(marks b 2 g).card,o.tag.card⟩
def survivors (r : H → Run) := ∑ j, ((r j).atom 2).stay
def hit (detail : Bool) (r : H → Run) : ℕ :=
  if detail=true ∧ hasWide r then 1 else 0

theorem countLive (o : Overlay b g) (detail : Bool)
    (l : Legal b g r (useTag detail r)) (v : ∀ j, (r j).valid) :
    (centers (stepGroup b g r (useTag detail r))).card = survivors r := by
  rw [centers,survivors,card_eq_sum_ones,sum_filter]
  apply sum_congr rfl
  intro j _
  have a := l.nextAge o j
  have h := (Stage.atZero a.1).symm.trans a.2.1
  rw [Run.endStay _ _ (v j),if_congr h rfl rfl]
  cases ((r j).atSlot 3).live <;> rfl

theorem nextCount (o : Overlay b g) (detail : Bool)
    (l : Legal b g r (useTag detail r)) (v : ∀ j, (r j).valid) :
    ∃ next : Overlay (b+1) (stepGroup b g r (useTag detail r)),
      next.count = o.count.next (Fintype.card H) (moving r).card (survivors r) (hit detail r) := by
  obtain ⟨next,x,y,z,tx,ty,tz⟩ := l.transition o
  refine ⟨next,?_⟩
  rw [Overlay.count,x,y,tx,ty,tz,z,markCount,countLive o detail l v]
  rfl

def exactRate (u b : ℕ) (g : Stage) (r : Run) : ℚ :=
  if r=.dark then 1 else g.rate u b r.first
def overlayRate (u : ℕ) (o : Overlay b g) (j : H) (r : Run) : ℚ :=
  if r=.dark then 1 else Stage.price u b (o.bin j) (o.tagAt j) (decide (2 ≤ r.first))
def adjusted (detail : Bool) (r : H → Run) : ℚ :=
  if detail then if hasWide r then ((copies r 2:ℚ)-copies r 0)/2 else (copies r 0:ℚ)
  else (copies r 2:ℚ)
def coefficient (u : ℕ) (o : Overlay b g) (detail : Bool) (r : H → Run) : ℚ :=
  (∏ j, overlayRate u o j (r j)) * adjusted detail r / 16^(Fintype.card H)

omit [DecidableEq H] in
theorem exactPositive (u b : ℕ) (g : Stage) (r : Run) : 0 ≤ exactRate u b g r := by
  unfold exactRate
  split
  · exact zero_le_one
  exact Stage.ratePos .. 

theorem coefficientBound (hu : Width u) (o : Overlay b g) (detail : Bool) (r : H → Run) :
    (∏ j, cost (g j) u b (useTag detail r j) (r j)) ≤ coefficient u o detail r := by
  have e (j : H) : cost (g j) u b (useTag detail r j) (r j) =
      exactRate u b (g j) (r j) * (((r j).atom (boost (useTag detail r j))).copies:ℚ)/16 := by
    by_cases a : r j=.dark
    · norm_num [cost,exactRate,a,Run.atom]
    simp [cost,exactRate,a]
  simp_rw [e]
  rw [prod_div_distrib,prod_mul_distrib,prod_const,card_univ,coefficient,adjusted,← splitWeight]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply prod_le_prod (fun _ _ => exactPositive ..)
  intro j _
  unfold exactRate overlayRate
  split
  · exact le_rfl
  exact o.channel hu _ _

variable {X : Type} [DecidableEq X] {p : X → Path} {key : X → Fin u} {w : Path}
  {S : H → Finset X} {M : H → ℚ}

def dest (s : Count) (detail : Bool) (r : H → Run) : Count :=
  s.next (Fintype.card H) (moving r).card (survivors r) (hit detail r)

theorem advanceJoint
    (hu : Width u) (hw : (w.site 0).val < u)
    (hp : ∀ j, ∀ x ∈ S j, ((p x).site 0).val < u) (hb : b < 11)
    (old : ∀ j, History p key w (S j) b (M j) (g j))
    (o : Overlay b g) (detail : (H → Run) → Bool)
    (f : (H → X) → (H → Fin (radix b)) → ℚ) (hf : ∀ x z, 0 ≤ f x z)
    (V : Count → (H → Run) → (H → Fin (radix b)) → ℚ) (hv : ∀ s r z, 0 ≤ V s r z)
    (next : ∀ (r : H → Run) (T : H → Finset X) (N : H → ℚ),
      (∀ j, T j ⊆ S j) → (∀ j, (T j).Nonempty) →
      (∀ j, ∀ x ∈ T j, Models (p x) w (4*b) (r j)) →
      ∀ (a : H → Stage) (o' : Overlay (b+1) a),
      (∀ j, History p key w (T j) (b+1) (N j) (a j)) →
      ∀ z, ∑ x ∈ Fintype.piFinset T, f x z ≤ (∏ j, N j) * V o'.count r z) :
    (∑ x ∈ Fintype.piFinset S, ∑ z, f x z) ≤
    (∏ j, M j) * ∑ i : Choices g u b, ∑ z, let r := picked i
      coefficient u o (detail r) r * V (dest o.count (detail r) r) r z := by
  refine (joint hu hw hp hb old (fun r => useTag (detail r) r) f hf
    (fun r => V (dest o.count (detail r) r) r) (fun r => hv _ r) ?_).trans ?_
  · intro r T N sub ne m hist z
    have phys : ∀ j, ∃ x ∈ S j, Models (p x) w (4*b) (r j) := by
      intro j
      obtain ⟨x,hx⟩ := ne j
      exact ⟨x,sub j hx,m j x hx⟩
    have v : ∀ j, (r j).valid := by
      intro j
      obtain ⟨_,_,h⟩ := phys j
      exact h.1
    obtain ⟨a,e⟩ := nextCount o _ (legalPhysical old phys (detail r)) v
    have h := next r T N sub ne m _ a hist z
    rw [e] at h
    exact h
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun j _ =>
    (Nat.cast_nonneg _).trans (totalHistory hu hw (old j)))
  exact sum_le_sum fun i _ => sum_le_sum fun z _ =>
    mul_le_mul_of_nonneg_right (coefficientBound hu o _ _) (hv ..)
#print axioms advanceJoint
end
end Short2755.Primary.RootGame.Alias29.Reentry
