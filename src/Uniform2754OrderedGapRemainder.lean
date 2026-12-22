import Uniform2754OrderedGapArrival
import Uniform2754OrderedGapHistogram
import Uniform2754OrderedGapLines

-- Uniform2754OrderedGapStateRate
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single
open Contacts Paths Finset Batch
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000
variable {n u b : ℕ} {g : Fin n → Status} {w : Paired.Window}

def present (t : ℕ) : ℚ := if t=0 then 0 else 1

def stateRate (n u b : ℕ) (w : Paired.Window) :=
  32 * startRate u b * (n-w.k-w.x-w.y-w.z : ℕ) +
    ((w.y:ℚ)+7*present w.ty+2*w.z+6*present w.tz)/128

private theorem charge_label (hu : Width u) (hb : b<11) (h : Limit4 b g) (j : Fin n) :
    loadRate g u b j ≤
      (if j∈atAge b g 4 then 32 * startRate u b else 0) +
      (if j∈atAge b g 2 then 1/128 else 0) +
      (if j∈atAge b g 3 then 2/128 else 0) +
      (if j∈star b g 2 then 7/128 else 0) +
      (if j∈star b g 3 then 6/128 else 0) := by
  have t (d : Bool) :
      sideRate (g j) u b (some d) ≤ Paired.gate u b d (ageAt b (g j)) (badge (g j)) := by
    have z := h.1.1 j
    have y := (legalAge z).1
    rw [sideRate]
    split
    · rename_i q
      rw [y.mpr q];norm_num [Paired.gate,enter]
    rename_i q
    simpa only [Paired.gate,tariff,if_neg (mt y.mp q)] using tariffRate hu hb z (if d then 2 else 0)
  refine le_trans (mul_le_mul_of_nonneg_right (add_le_add (t false) (t true))
    (by norm_num : (0:ℚ)≤16)) ?_
  have tag := (legalAge (h.1.1 j)).2
  have ne := h.2 j
  have m := mem_range.mp (ageBound j g b)
  simp only [atAge,Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.star,
    ageCohort,mem_filter,mem_univ,true_and]
  generalize ageAt b (g j)=a at *
  generalize badge (g j)=d at *
  have u : d=1 ∨ d=4 := by omega
  rcases u with rfl|rfl <;> interval_cases a <;> norm_num [Paired.gate,enter] <;> linarith

theorem rate_window (hu : Width u) (hb : b<11) (h : Describes b g w) :
    (∑ j,loadRate g u b j) ≤ stateRate n u b w := by
  refine le_trans (sum_le_sum (fun j _ => charge_label hu hb h.reach j)) ?_
  have count (S : Finset (Fin n)) (v : ℚ) :
      (∑ j : Fin n,if j ∈ S then v else 0) = S.card * v := by
    rw [←sum_filter,show univ.filter (fun j => j ∈ S) = S by ext; simp,sum_const,nsmul_eq_mul]
  simp only [sum_add_distrib,count]
  let s := summary b g
  have fit := FitsSummary.ofDesc h
  have bd (a t : ℕ) (ha : a<4) (z : t=0 → s.badges a=0) :
      (s.badges a:ℚ) ≤ present t := by
    unfold present
    split
    · rw [z ‹_›];norm_num
    exact_mod_cast fit.maxStar a ha
  have y := bd 2 _ (by decide) fit.ty
  have z := bd 3 _ (by decide) fit.tz
  have total := fit.all
  simp only [sum_range_succ,sum_range_zero,zero_add,fit.k,fit.x,fit.y] at total
  have size := fit.size
  have l := fit.z
  have e : s.pop 4 = n-w.k-w.x-w.y-w.z+(w.z-s.pop 3) := by unfold s; omega
  change (s.pop 4:ℚ)*(32 * startRate u b) + (s.pop 2:ℚ)*(1/128) +
    (s.pop 3:ℚ)*(2/128) + (s.badges 2:ℚ)*(7/128) + (s.badges 3:ℚ)*(6/128) ≤ _
  have le : s.pop 3 ≤ w.z := fit.z
  have eq : s.pop 2 = w.y := fit.y
  rw [e,eq,Nat.cast_add,Nat.cast_sub le,stateRate]
  have d : (s.pop 3:ℚ) ≤ w.z := by exact_mod_cast le
  have m := mul_le_mul_of_nonneg_right (flatTop hu hb) (sub_nonneg.mpr d)
  linarith

#print axioms rate_window
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single

-- Uniform2754OrderedGapSplit
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single
open Contacts Paths Finset Batch
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000
variable {n u b : ℕ} {g : Fin n → Status} {w : Paired.Window}

def remainder (n u b : ℕ) (w : Paired.Window) (m : ℕ) (L : ℕ → ℚ) :=
  ∑ r ∈ range (n-w.k-w.x+1), if r < m then 0 else
    stateRate n u b w ^ r / r.factorial * L (min n (recentCount w+r))

def retained (m : ℕ) (A : ℕ → ℕ → ℚ) (x y : ℕ) :=
  if x+y < m then max 0 (A x y) else 0

def splitCost (n u b : ℕ) (w : Paired.Window) (m : ℕ) (A : ℕ → ℕ → ℚ) (L : ℕ → ℚ) :=
  contractCost n u b w (retained m A) + remainder n u b w m L

theorem degreeMass_window (hu : Width u) (hb : b<11) (h : Describes b g w) (r : ℕ) :
    degreeMass g u b r ≤ stateRate n u b w ^ r / r.factorial := by
  rw [mass_eq]
  exact (coeff_prod_bound univ _ rate_nn r).trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀
      (sum_nonneg fun i _ => rate_nn i) (rate_window hu hb h) _) (by positivity))

theorem cover_split (hu : Width u) (hb : b < 11) (h : Describes b g w)
    {A : ℕ → ℕ → ℚ} {q : ℚ} {m : ℕ} (X : Pick (Fin n) → ℚ)
    (e : ∀ p, X p = A (load p false) (load p true))
    (L : ℕ → ℚ) (pos : ∀ a, 0 ≤ L a)
    (tail : ∀ p, weight g u b p ≠ 0 → X p ≤
      16^(load p false + load p true) * L (min n (recentCount w+(load p false+load p true))))
    (r : splitCost n u b w m A L ≤ q) :
    (∑ p,weight g u b p * X p) ≤ q := by
  let R := retained m A
  have nn : ∀ x y, 0 ≤ R x y := by
    intro x y
    unfold R retained
    split
    · exact le_max_left ..
    exact le_rfl
  have front : (∑ p, weight g u b p * R (load p false) (load p true)) ≤
      contractCost n u b w R := by
    refine (tabulate hu hb h.reach R nn).trans ?_
    unfold contractCost
    rw [←Arrival.contract_dot (FitsSummary.ofDesc h),Arrival.packed_eq h.reach,Arrival.raw_eq h.reach]
    exact Arrival.charge_mono (Arrival.arrival_under (FitsSummary.ofDesc h) hu hb) _ _ _ nn
  let J := fun a => if a < m then (0:ℚ) else L (min n (recentCount w+a))
  have rest : (∑ a ∈ range (n-w.k-w.x+1),degreeMass g u b a * J a) ≤
      remainder n u b w m L := by
    refine sum_le_sum fun a _ => ?_
    unfold J
    split
    · simp
    exact mul_le_mul_of_nonneg_right (degreeMass_window hu hb h a) (pos _)
  simp only [degreeMass,sum_mul,ite_mul,zero_mul] at rest
  rw [sum_comm] at rest
  refine le_trans ?_ ((add_le_add front rest).trans r)
  rw [←sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  by_cases z : weight g u b p = 0
  · simp [z]
  have c := capLoads h z
  rw [sum_ite_eq,if_pos (mem_range.mpr (by omega)),mul_assoc,←mul_add]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun _ _ => rateNonneg ..)
  unfold R retained J
  split
  · rw [mul_zero,add_zero,e]
    exact le_max_right ..
  rw [zero_add]
  exact tail p z

#print axioms cover_split
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single

-- Uniform2754OrderedGapSplitWord
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single
open Contacts Paths Finset Batch
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 18000
variable {n u b : ℕ} {g : Fin n → Status} {w : Window}

/-- Keep a separate allowance for each upper bound on the number of recent
labels. A state may either use the full growth bound or expand a prefix
of its possible arrival degrees. -/
structure SplitEstimate (n u : ℕ) (b : Fin 11) (c : ℕ) (V : Summary → ℕ → ℚ)
    (Q : ℕ → Scalar) (L : ℕ → ℕ → ℚ) : Prop where
  pos : ∀ a t, 0 ≤ L a t
  mono : ∀ a, Monotone (L a)
  nn : ∀ s r, 0 ≤ V s r
  out : ∀ s w, FitsSummary n w s → ∀ r, V s r ≤ L b.val (min n (r+w.x+w.y+w.z))
  cap : ∀ a, a < b.val → ∀ i j w,
    0 ≤ Q (a+1) i j w ∧ Q (a+1) i j w ≤ L a (min n (recentCount w))
  last : ∀ i j w s, FitsSummary n w s → ∃ cut : ℕ,
    splitCost n u b.val w cut
      (shortCell u n b c (s.pop 0) i (V s)) (L b.val) ≤ Q b.val i j w ∨
      growth n (L b.val) (recentCount w) ≤ Q b.val i j w
  next : ∀ a, a < b.val → ∀ i j w s, FitsSummary n w s → ∃ cut : ℕ,
    splitCost n u a w cut
      (fun x y => avg (fun r => wholeRow u a n w i j (Q (a+1)) r (counts x y))) (L a) ≤ Q a i j w ∨
      growth n (L a) (recentCount w) ≤ Q a i j w

theorem SplitEstimate.toWord {b : Fin 11} {c : ℕ} {V : Summary → ℕ → ℚ} {Q : ℕ → Scalar}
    {L : ℕ → ℕ → ℚ} (h : SplitEstimate n u b c V Q L) (hu : Width u) (hi : n≤73) (hc : c<4) :
    WordCheck (n:=n) u b c (fun g => V (summary b.val g)) Q := by
  constructor
  · intro i j g w t
    obtain ⟨cut,payment|payment⟩ := h.last i j w _ (FitsSummary.ofDesc t)
    · unfold compressed
      have linear {A B : Type} [Fintype A] [Fintype B] (W : B → ℚ) (X : A → B → ℚ) :
          avg (fun a => ∑ r,W r*X a r) = ∑ r,W r * avg (fun a => X a r) := by
        unfold avg
        rw [sum_comm,sum_div]
        exact sum_congr rfl fun _ _ => by rw [←mul_sum,mul_div_assoc]
      rw [linear]
      refine cover_split hu b.isLt t _ ?_ (L b.val) (h.pos _) ?_ payment
      · intro p; rw [shortCell,countsLoad]; rfl
      intro p m
      have e := final_charge b hc hi m t i V (L b.val) h.nn h.out
      rw [shortCell,countsLoad] at e
      exact e
    exact (final_growth hu b hc hi t i V (L b.val) (h.pos _) h.nn h.out).trans payment
  intro a ha i j g w t
  have nn := fun i j w => (h.cap a ha i j w).1
  have le := fun i j w => (h.cap a ha i j w).2
  obtain ⟨cut,payment|payment⟩ := h.next a ha i j w _ (FitsSummary.ofDesc t)
  · refine cover_split hu (ha.trans b.isLt) t _ ?_ (L a) (h.pos _) ?_ payment
    · intro p; rw [countsLoad]
    exact fun _ m => step_charge hi m t i j _ _ (h.mono a) (h.pos _) nn le
  exact (step_growth hu (ha.trans b.isLt) hi t i j _ _ (h.mono a) (h.pos _) nn le).trans payment

#print axioms SplitEstimate.toWord
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single

-- Uniform2754OrderedGapWord57
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Forest.Physical
open Paired.Forest
def word57 (k : Fin 3) (n j : ℕ) (q : ℚ) :=
  ∃ (b : Fin 11) (c : ℕ), j=4*b.val+c ∧ c<4 ∧
    ∃ (hj : 4*b.val+c<26) (V : Fin 63 → Tier → ℚ) (Q : ℕ → Paired.Scalar),
      (∀ i ∈ kept57 n j,∀ s,0 ≤ V i s) ∧
      (∀ i ∈ kept57 n j,∃ (w : WindowPlan (4*b.val+c) i) (hw : w.depth ≤ 11),
        ∀ s,Tier.ok n s → Menu n k hj w hw (b.val+1)
          (forecast n k (4*b.val+c) s) (V i s)) ∧
      Single.WordCheck (n:=n) (Event.width k) b c
        (fun g r => ∑ i ∈ kept57 n j,V i (grouping n c (Single.summary b.val g) r)) Q ∧
      commonPrice k n * (Load.unitCap k * Paired.starting (Event.width k) n false (Q 0)) ≤ q

theorem word57.bound (lo : 29 ≤ n) (hi : n ≤ 73)
    {q : ℚ} {j : ℕ} (h : word57 k n j q) :
    smallGap k n j ≤ q := by
  rw [smallGap_eq]
  obtain ⟨b,c,rfl,hc,hj,V,Q,nn,e,x,z⟩ := h
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by unfold commonPrice Load.common; positivity)) z
  let S := kept57 n (4*b.val+c)
  refine Single.poolPrice (lengthEvent _) S
    (fun i g r => V i (grouping n c (Single.summary b.val g) r)) (by omega) hc
    (fun _ _ _ _ h => h.1.1.1) (fun i h _ _ => nn i h _) ?_ Q x
  intro i h
  obtain ⟨w,hw,t⟩ := e i h
  exact menuPaid lo hi hj hc w hw (V i) t

theorem before_of_word
    (lines : ∀ k n, 29 ≤ n → n ≤ 73 → Active k n → ∀ j, j < 26 →
      individual57 k n j (fee57 k n j) ∨ word57 k n j (fee57 k n j)) :
    BeforePaid gapFee := by
  apply EarlyGap.paid
  apply gapFee_covered
  intro k n lo hi a j hj
  exact (lines k n lo hi a j hj).elim (individual57.bound lo hi) (word57.bound lo hi)

#print axioms before_of_word
end Forest.Physical
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
