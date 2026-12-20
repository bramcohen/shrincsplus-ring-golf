import Uniform2754IncompleteSolve

namespace Uniform2754.IncompleteSlots.Policy
open Finset
noncomputable section
set_option maxHeartbeats 1800000

/-- Each entry records the available count in a width class on one actual input. -/
abbrev Stock := List (Weight × ℕ)
def names (s : Stock) := (s.map Prod.snd).sum
def width (s : Stock) := (s.map fun r => r.1.w * r.2).sum
def credit (s : Stock) (v : ℕ) := (s.map fun r => min v r.1.w * r.2).sum

theorem fractional (s : Stock) (v : ℕ) : min v (width s) ≤ credit s v := by
  induction s with
  | nil => simp [credit,width]
  | cons r s ih =>
    change min v (r.1.w*r.2 + width s) ≤ min v r.1.w*r.2 + credit s v
    by_cases h : r.1.w ≤ v
    · rw [min_eq_right h];omega
    rw [min_eq_left (by omega : v ≤ r.1.w)]
    by_cases e : r.2 = 0
    · simpa [e] using ih
    have : v ≤ v*r.2 := Nat.le_mul_of_pos_right v (by omega)
    omega

theorem capacity (s : Stock) (w : ℕ) (h : ∀ r ∈ s, r.1.w ≤ w) : width s ≤ w * names s := by
  induction s with
  | nil => simp [width,names]
  | cons r s ih =>
    change r.1.w*r.2 + width s ≤ w*(r.2+names s)
    rw [Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (h r (by simp))) (ih (fun t ht => h t (List.mem_cons_of_mem _ ht)))

/-- A certificate on a single inventory. The fractional branch pays at
least one after dividing its credits by v. The full branch keeps a
sufficient prefix of this class and recurses on the remaining inventory. -/
inductive Covers : Stock → SPoly → Prop
  | grant (s : Stock) : Covers s sone
  | fraction (s : Stock) (v : ℕ) (pos : 0 < v) (paid : v ≤ credit s v) :
      Covers s (unit (s.map Prod.fst) v)
  | take (wt : Weight) (a m : ℕ) (s : Stock) (P Q : SPoly) (haveNames : m ≤ a)
      (tail : Covers s Q) (bound : ∀ j l e, smul (row wt m) Q j l e ≤ P j l e) :
      Covers ((wt,a)::s) P

theorem select (v w a : ℕ) (pos : 0 < v) (hw : 0 < w) :
    let m := min a ((v+w-1)/w)
    m = a ∨ v ≤ w*m := by
  dsimp
  by_cases h : a ≤ (v+w-1)/w
  · exact .inl (min_eq_left h)
  rw [min_eq_right (by omega : (v+w-1)/w ≤ a)]
  right
  have e := Nat.div_lt_iff_lt_mul hw |>.mp (Nat.lt_succ_self ((v+w-1)/w))
  rw [Nat.succ_mul,Nat.mul_comm _ w] at e
  omega

theorem branch {s : Stock} {p q : Prop} [Decidable p] [Decidable q]
    {u f : SPoly} {c v : ℚ≥0} (a : Covers s u) (b : Covers s f) :
    Covers s (if p then (u,c) else if q then (sone, (1:ℚ≥0)) else (f,v)).1 := by
  split_ifs
  · exact a
  · exact .grant _
  exact b

theorem solveCovers (pen : ℚ≥0) (s : Stock) (v : ℤ) (L : ℕ)
    (order : s.Pairwise (fun r t => t.1.w ≤ r.1.w))
    (budget : names s ≤ L) (enough : v ≤ (width s : ℤ)) :
    Covers s (solve pen (s.map Prod.fst) v L).1 := by
  induction s generalizing v L with
  | nil =>
    simp [width] at enough
    simp only [List.map_nil,solve,if_pos enough]
    exact .grant _
  | cons r s ih =>
    obtain ⟨wt,a⟩ := r
    obtain ⟨largest,tail⟩ := List.pairwise_cons.mp order
    change a + names s ≤ L at budget
    have cap := capacity ((wt,a)::s) wt.w (by simpa using largest)
    have can := cap.trans (Nat.mul_le_mul_left _ budget)
    have big : ¬ (wt.w * L : ℤ) < v := by
      rw [←Nat.cast_mul];omega
    simp only [List.map_cons,solve,if_neg big]
    split
    · exact .grant _
    rename_i pos
    have hw : 0 < wt.w := by
      by_contra! z
      rw [show wt.w = 0 by omega, Nat.zero_mul] at can
      omega
    refine branch ?_ ?_
    · apply Covers.fraction ((wt,a)::s) v.toNat (by omega)
      exact le_trans (by omega : v.toNat ≤ min v.toNat (width ((wt,a)::s))) (fractional _ _)
    let m := min a ((v.toNat+wt.w-1)/wt.w)
    have ma : m ≤ a := min_le_left ..
    have mv : m ≤ ((v+wt.w-1)/wt.w).toNat := by
      rw [show (v+wt.w-1) = ((v.toNat+wt.w-1 : ℕ) : ℤ) by omega,←Int.natCast_ediv,Int.toNat_natCast]
      exact min_le_right ..
    have rem : v - wt.w*m ≤ (width s : ℤ) := by
      change v ≤ ((wt.w*a + width s : ℕ) : ℤ) at enough
      rw [←Nat.cast_mul]
      rcases select v.toNat wt.w a (by omega) hw with e|e
      · change m = a at e
        rw [e];omega
      change v.toNat ≤ wt.w*m at e
      omega
    refine Covers.take wt a m s _ _ ma (ih _ (L-m) tail (by omega) rem) ?_
    intro j l e
    apply single_le_sum (f:=fun u : ℕ => smul (row wt u)
      (solve pen (s.map Prod.fst) (v-(wt.w:ℤ)*u) (L-u)).1 j l e) (a:=m)
    · exact fun _ _ => zero_le
    exact mem_range.mpr (by omega)

#print axioms solveCovers
end
end Uniform2754.IncompleteSlots.Policy

namespace Uniform2754.IncompleteSlots.Policy
open Finset
noncomputable section

/-- The reverse list is evaluated from its tail. The new slot sees exactly
the j previously selected names in addition to the starting population. -/
theorem maskStep (S : ℕ → ℕ → SPoly) (i a j l e u v w : ℕ) (rest : List ℕ) :
    maskPoly S rest a j l e * S i (a+j) u v w ≤
      maskPoly S (i::rest) a (j+u) (l+v) (e+w) := by
  rw [maskPoly]
  refine le_trans ?_ (single_le_sum (fun _ _ => zero_le) (a:=j) (mem_range.mpr (by omega)))
  refine le_trans ?_ (single_le_sum (fun _ _ => zero_le) (a:=l) (mem_range.mpr (by omega)))
  refine le_trans ?_ (single_le_sum (fun _ _ => zero_le) (a:=e) (mem_range.mpr (by omega)))
  simp

theorem orderedClasses (inner : Bool) (i J : ℕ) (tail : ℤ) (h : J ≤ 8) :
    (classes inner i J tail).Pairwise (fun a b => b.w ≤ a.w) := by
  interval_cases J <;> cases inner <;>
    simp [classes,List.range_succ,List.pairwise_cons]

theorem marksCover (capf : ℕ → ℕ → ℕ → ℕ) (pen : ℚ≥0) (inner : Bool) (i t q p : ℕ)
    (s : Stock) (P : SPoly)
    (chosen : marks capf pen inner i t q p = some P)
    (layout : s.map Prod.fst = classes inner i (shape capf inner i t q p).1 (shape capf inner i t q p).2.2)
    (budget : names s ≤ q) (enough : (shape capf inner i t q p).2.1 ≤ (width s : ℤ)) :
    Covers s P := by
  have limit : (shape capf inner i t q p).1 ≤ 8 := by
    simp only [shape]
    split_ifs <;> simp
  have order := orderedClasses inner i _ (shape capf inner i t q p).2.2 limit
  rw [←layout,List.pairwise_map] at order
  have h := solveCovers pen s _ q order budget enough
  rw [layout] at h
  simp only [marks] at chosen
  split_ifs at chosen
  exact Option.some.inj chosen ▸ h

/-- Deduct the per-label horizon grant first. Each excluded label costs
only the excess of its conflict width over that grant. -/
theorem residual {n q p d conflict cap goal : ℕ} (f : Fin n → ℕ)
    (prior : Finset (Fin n)) (s : Stock) (load : n ≤ q) (count : prior.card ≤ p)
    (required : goal ≤ cap + ∑ a, f a)
    (overlap : ∀ a ∈ prior, f a ≤ conflict)
    (retained : ∑ a ∈ univ \ prior, (f a-d) ≤ width s) :
    (goal : ℤ) - q*d - p*((conflict-d : ℕ) : ℤ) - cap ≤ (width s : ℤ) := by
  have first : ∑ a ∈ prior, (f a-d) ≤ p*(conflict-d) := by
    refine le_trans (sum_le_sum (fun a h => Nat.sub_le_sub_right (overlap a h) d)) ?_
    rw [sum_const,nsmul_eq_mul]
    exact Nat.mul_le_mul_right _ count
  have total : ∑ a, f a ≤ ∑ a, (d + (f a-d)) :=
    sum_le_sum fun a _ => by omega
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,
    Nat.cast_id,←sum_sdiff (subset_univ prior) (f:=fun a => f a-d)] at total
  have := Nat.mul_le_mul_right d load
  rw [←Nat.cast_mul,←Nat.cast_mul]
  omega

#print axioms residual
#print axioms maskStep
#print axioms marksCover
end
end Uniform2754.IncompleteSlots.Policy

namespace Uniform2754.IncompleteWord
open Finset
noncomputable section
set_option maxHeartbeats 1500000

/-- Split by actual arrival slot before allowing any further relaxation. -/
theorem freshPartition (p : ℕ → ℚ≥0) (avoid M : ℕ) (b : Bool) :
    freshOn p (after avoid) M b + freshOn p (fun j => !after avoid j) M b =
      freshOn p (fun _ => true) M b := by
  unfold freshOn
  rw [←sum_add_distrib]
  exact sum_congr rfl fun j _ => by cases e : after avoid j <;> simp [e]

theorem partitionStep (p : ℕ → ℚ≥0) (avoid : ℕ) (r : ℚ≥0)
    (bad good : Dist) (M I : ℕ) :
    (push (freshOn p fun _ => true) avoid r bad M I +
      push (freshOn p (after avoid)) avoid r good M I) +
      push (freshOn p fun j => !after avoid j) avoid r good M I =
    push (freshOn p fun _ => true) avoid r (fun m i => bad m i + good m i) M I := by
  unfold push
  simp only [←sum_add_distrib]
  refine sum_congr rfl fun m _ => sum_congr rfl fun h _ => sum_congr rfl fun b _ => ?_
  split
  · rw [add_assoc,←mul_add,←add_mul,freshPartition,add_mul]
  simp

def allFresh (p : ℕ → ℚ≥0) (fee : ℚ≥0) (avoid k : ℕ) : ℕ → Dist
  | 0 => start p fee avoid k
  | n+1 => push (freshOn p fun _ => true) avoid (n+1 : ℚ≥0)⁻¹ (allFresh p fee avoid k n)

theorem tensorPartition (p : ℕ → ℚ≥0) (fee : ℚ≥0) (M k n i : ℕ) :
    tensor p fee false M k n i + tensor p fee true M k n i =
      allFresh p fee (M%8) k n M i := by
  have aux (a n : ℕ) : (fun m s => (tensorPair p fee a k n).1 m s +
      (tensorPair p fee a k n).2 m s) = allFresh p fee a k n := by
    induction n with
    | zero => funext m s; simp [tensorPair,allFresh]
    | succ n ih =>
      funext m s
      rw [tensorPair,allFresh,←ih]
      exact partitionStep ..
  exact congrFun (congrFun (aux (M%8) n) M) i

#print axioms tensorPartition
end
end Uniform2754.IncompleteWord
