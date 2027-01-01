import Uniform2752InteriorJointStarts
import Uniform2752InteriorJointSwap

/-! JointPinned2752. One pooled conditional test over the accepted columns. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands Contacts Contacts.GuardMask PhysicalRanks
open Short2755.Primary.RootGame.Alias29.Reentry
open Paths Batch InteriorFoldRecur Sites
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 26000
variable {k : Fin 3} {q : ℕ}

theorem ownerPut (k : Fin 3) (a : Ticket) (t : Column) :
    Event.owner k (putCol k a t) = Event.owner k a := by
  change (draw k (putCol k a t)).1.1 = (draw k a).1.1
  simp [putCol]

theorem centersPut {J : Type} (k : Fin 3) (f : J ↪ Fin q) (a : Bucket q) (r : Ticket)
    (t : Pins J) :
    centersAt k (putCols k f (a,r) t).1 (putCols k f (a,r) t).2 0 =
      centersAt k a r 0 := by
  rw [startsSite,startsSite]
  change Boundary.centerSet (Event.owner k (putCol k r t.2))
    (fun j => Event.owner k ((putCols k f (a,r) t).1 j)) =
      Boundary.centerSet (Event.owner k r) (fun j => Event.owner k (a j))
  rw [ownerPut]
  apply congrArg (Boundary.centerSet (Event.owner k r))
  funext j
  simp only [putCols]
  split <;> simp only [ownerPut]

theorem fixedInitial (S : Source k q) (c : Case) (u : Trace11)
    (z : Finset (Fin q) × Offsets) (t : Columns (finalState u).2.2.1.val z.2)
    (f : RosterFor q u z.2) (a : Bucket q) (r : Ticket)
    (nz : fixedDraw S c u z t f a r ≠ 0) : centersAt k a r 0 = z.1 := by
  obtain ⟨x,hx,_⟩ := exists_ne_zero_of_sum_ne_zero nz
  obtain ⟨hm,pair⟩ := mem_filter.mp (mem_filter.mp hx).1
  have h := (support_fields (mem_filter.mp hm).2 c).2.1
  exact h.symm.trans (congrArg Prod.fst pair)

theorem forcedInitial (S : Source k q) (c : Case) (u : Trace11)
    (z : Finset (Fin q) × Offsets) (t : Columns (finalState u).2.2.1.val z.2)
    (f : RosterFor q u z.2) (a : Bucket q) (r : Ticket)
    (off : centersAt k a r 0 ≠ z.1) : forcedDraw S c u z t f a r = 0 := by
  by_contra nz
  let b : Pins (Fin (finalState u).2.2.1.val ⊕ Fin z.2.1.val) :=
    (Sum.elim t.2.1 t.2.2,t.1)
  exact off ((centersPut k f a r b).symm.trans
    (fixedInitial S c u z t f (putCols k f (a,r) b).1 (putCols k f (a,r) b).2 nz))

theorem normalSum {X : Type} (k : Fin 3) (T : Finset X) (f : X → Draw q) :
    normalized k (fun a r => ∑ x ∈ T, f x a r) = ∑ x ∈ T, normalized k (f x) := by
  unfold normalized
  simp_rw [avg_fsum]
  rw [sum_mul]

def pinScale (k : Fin 3) (q : ℕ) (u : Trace11) (o : Offsets) : ℚ :=
  ((16*2^k.val-1 : ℕ) : ℚ)^(q-u.1.2.2.1.val) * 2^200 /
    (1020^(1+(finalState u).2.2.1.val+o.1.val) * (o.1.val.factorial : ℚ))

def pinnedTotal (S : Source k q) (c : Case) (u : Trace11) (I : Finset (Fin q))
    (o : Offsets) :=
  ∑ t : Columns (finalState u).2.2.1.val o with accepts o t = 1,
    ∑ f, startMean k I (forcedDraw S c u (I,o) t f)

theorem pinnedExact (S : Source k q) (c : Case) (u : Trace11)
    (I : Finset (Fin q)) (size : I.card = u.1.2.2.1.val) (o : Offsets) :
    normalized k (pairDraw S.family c u (I,o)) =
      pinScale k q u o * pinnedTotal S c u I o := by
  have e : pairDraw S.family c u (I,o) =
      fun a r => ∑ t, columnDraw S c u (I,o) t a r / (o.1.val.factorial : ℚ) :=
    funext fun a => funext fun r => columnSplit S c u (I,o) a r
  rw [e,normalSum k univ (fun t a r => columnDraw S c u (I,o) t a r /
    (o.1.val.factorial : ℚ)),pinnedTotal,mul_sum,sum_filter]
  refine sum_congr rfl fun t _ => ?_
  rw [divideDraw]
  by_cases h : accepts o t = 1
  · have col : columnDraw S c u (I,o) t =
        fun a r => ∑ f, fixedDraw S c u (I,o) t f a r :=
      funext fun a => funext fun r => fixedSplit S c u (I,o) t a r
    rw [if_pos h,col,normalSum k univ (fixedDraw S c u (I,o) t),Finset.sum_div,mul_sum]
    refine sum_congr rfl fun f _ => ?_
    rw [fixedAverage,startsExact k I _ (forcedInitial S c u (I,o) t f),size]
    unfold pinScale
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  · rw [if_neg h,rejectedColumn S c u (I,o) t h,zero_div]

theorem pinnedBound (S : Source k q) (c : Case) (u : Trace11)
    (I : Finset (Fin q)) (size : I.card = u.1.2.2.1.val)
    (o : Offsets) (g : ℕ → ℚ) (P : ℚ) :
    normalized k (pairDraw S.family c u (I,o)) ≤ allowance k q u g o * P ↔
    pinnedTotal S c u I o ≤ (orderedCount (finalState u).2.2.1.val o.2 : ℚ) *
      (g (finalState u).2.1.val / 2048)^o.1.val * P := by
  have pos : 0 < pinScale k q u o := by
    unfold pinScale
    exact div_pos (mul_pos (startPos k _) (by positivity))
      (mul_pos (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos _)))
  have e : allowance k q u g o * P = pinScale k q u o *
      ((orderedCount (finalState u).2.2.1.val o.2 : ℚ) *
        (g (finalState u).2.1.val / 2048)^o.1.val * P) := by
    unfold allowance guardCost guardUnit pinScale
    rw [div_pow]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [pinnedExact S c u I size,e,mul_le_mul_iff_right₀ pos]

def PinnedTests (S : Source k q) (c : Case) (u : Trace11) (g : ℕ → ℚ) (w : Weight) : Prop :=
  (∀ i, 0 ≤ rowPrice k q u g w i) ∧
  ∀ I ∈ powersetCard u.1.2.2.1.val (univ : Finset (Fin q)), ∀ d : Pattern,
    let o := repAt (finalState u).2.2.1.val d
    Viable (finalState u).2.2.1.val o →
      pinnedTotal S c u I o ≤ (orderedCount (finalState u).2.2.1.val o.2 : ℚ) *
        (g (finalState u).2.1.val / 2048)^o.1.val * ∏ i, rowPrice k q u g w i

theorem pinnedTests_iff {S : Source k q} {c : Case} {u : Trace11} {g : ℕ → ℚ}
    {w : Weight} (hg : ∀ i, 0 ≤ g i) :
    PinnedTests S c u g w ↔ ScalarQuote S c u g w := by
  rw [← viable_iff hg]
  constructor
  · rintro ⟨nn,test⟩
    exact ⟨nn,fun I hi d hv =>
      (pinnedBound S c u I (mem_powersetCard.mp hi).2 (repAt _ d) g _).mpr (test I hi d hv)⟩
  · rintro ⟨nn,test⟩
    exact ⟨nn,fun I hi d hv =>
      (pinnedBound S c u I (mem_powersetCard.mp hi).2 (repAt _ d) g _).mp (test I hi d hv)⟩

#print axioms ownerPut
#print axioms centersPut
#print axioms fixedInitial
#print axioms forcedInitial
#print axioms normalSum
#print axioms pinnedExact
#print axioms pinnedBound
#print axioms pinnedTests_iff
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
