import Uniform2754OutsideTripleInteriorDual
import Uniform2754OutsideStoredInteriorWidth
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Narrow
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
section
open Finset
open scoped Classical
/-- Best spaced subset of the first m positions. -/
def spaced (g : ℕ) (w : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | x+1 => max (spaced g w x) (w x + spaced g w (x-(g-1)))
termination_by m => m
decreasing_by all_goals omega

theorem spacedNN (g : ℕ) (w : ℕ → ℚ) (m : ℕ) : 0 ≤ spaced g w m := by
  induction m with
  | zero => rw [spaced]
  | succ i ih => rw [spaced];exact le_max_of_le_left ih

/-- A block can carry arbitrary nonnegative masses summing to at most A.
Increments of the best spaced subset value are dual prices for the blocks. -/
theorem spacedBound {g M : ℕ} (hg : 0 < g) (w q : ℕ → ℚ) {A : ℚ}
    (nn : ∀ x < M, 0 ≤ q x)
    (block : ∀ t < M, (∑ x ∈ range M, if t ≤ x ∧ x < t+g then q x else 0) ≤ A) :
    (∑ x ∈ range M, w x * q x) ≤ spaced g w M * A := by
  let B := spaced g w
  let δ := fun t => B (t+1) - B t
  have pos (t) : 0 ≤ δ t := by
    apply sub_nonneg.mpr
    change spaced g w t ≤ spaced g w (t+1)
    conv => rhs; rw [spaced]
    exact le_max_left _ _
  have total (m) : (∑ t ∈ range m,δ t) = B m := by
    unfold δ
    rw [sum_range_sub,show B 0=0 by unfold B;rw [spaced],sub_zero]
  have partialSum (m) (h : m ≤ M) :
      (∑ t∈ range M,if t < m then δ t else 0) = B m := by
    rw [←sum_filter,show ((range M).filter fun t => t < m) = range m by
      ext i;simp only [mem_filter,mem_range];omega,total]
  have paid (x) (hx : x < M) :
      w x * q x ≤ ∑ t ∈ range M, δ t * (if t ≤ x ∧ x < t+g then q x else 0) := by
    have step (t) : δ t * (if t ≤ x ∧ x < t+g then q x else 0) =
        ((if t < x+1 then δ t else 0) - (if t < x-(g-1) then δ t else 0)) * q x := by
      split_ifs <;> first | omega | ring
    simp_rw [step]
    rw [←sum_mul,sum_sub_distrib,partialSum _ hx,partialSum _ (by omega)]
    apply mul_le_mul_of_nonneg_right _ (nn x hx)
    apply le_sub_iff_add_le.mpr
    change w x + B (x-(g-1)) ≤ spaced g w (x+1)
    conv => rhs; rw [spaced]
    exact le_max_right _ _
  apply le_trans (sum_le_sum fun x hx => paid x (mem_range.mp hx))
  rw [sum_comm]
  simp only [←mul_sum]
  apply le_trans (sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (block t (mem_range.mp ht)) (pos t))
  rw [←sum_mul,total]

#print axioms spacedBound
end

open Finset Interior.Schedule
open scoped Classical
section
def eligible (n j b p : ℕ) (child : ℕ → ℚ) (c x : ℕ) : ℚ :=
  if (c,x) ∈ wholeCandidates (width n j) b p then child (wholeJump (c,x)) else 0

def envelope (n j d b p : ℕ) (child : ℕ → ℚ) : ℚ :=
  ∑ c∈range 10, spaced (2^(11-duration j c)) (eligible n j b p child c) (2^c+1) *
    rate n j d (c,0)

private theorem splitSum (n j b p : ℕ) (child : ℕ → ℚ) (g : Token → ℚ) :
    (∑ e∈wholeCandidates (width n j) b p,child (wholeJump e) * g e) =
    ∑ c∈range 10,∑ x∈range (2^c+1), eligible n j b p child c x * g (c,x) := by
  let U := (range 10).sigma fun c => range (2^c+1)
  let f := fun z : Σ _ : ℕ, ℕ => (z.1,z.2)
  have inj : Function.Injective f := by
    rintro ⟨c,x⟩ ⟨d,y⟩ eq
    simp only [f,Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    rfl
  have cover : wholeCandidates (width n j) b p ⊆ U.image f := by
    rintro ⟨c,x⟩ h
    obtain ⟨l,u⟩ := (mem_tokens _).mp (wholeMem.mp h).1
    exact mem_image.mpr ⟨⟨c,x⟩,mem_sigma.mpr ⟨mem_range.mpr l,mem_range.mpr (Nat.lt_succ_of_le u)⟩,rfl⟩
  have eq : wholeCandidates (width n j) b p =
      (U.image f).filter (fun e => e∈wholeCandidates (width n j) b p) := by
    ext e
    exact ⟨fun h => mem_filter.mpr ⟨cover h,h⟩,fun h => (mem_filter.mp h).2⟩
  conv => lhs; rw [eq,sum_filter,sum_image inj.injOn]
  unfold U
  rw [sum_sigma]
  simp only [eligible,f,ite_mul,zero_mul]

theorem priceStep {n j d b p : ℕ} (child : ℕ → ℚ)
    (A : ℚ) (g : Token → ℚ) (gn : ∀ e∈tokens,0 ≤ g e)
    (cap : ∀ {c l E}, Cluster j c l E → (∑ e∈E,g e) ≤ rate n j d (c,0) * A) :
    (∑ e∈wholeCandidates (width n j) b p,child (wholeJump e)*g e) ≤
      envelope n j d b p child * A := by
  rw [splitSum,envelope,sum_mul]
  apply sum_le_sum
  intro c hc
  have tok (x : ℕ) (hx : x < 2^c+1) : (c,x) ∈ tokens :=
    (mem_tokens _).mpr ⟨mem_range.mp hc,Nat.le_of_lt_succ hx⟩
  rw [mul_assoc]
  refine spacedBound (by positivity) _ (fun x => g (c,x)) (fun x hx => gn _ (tok x hx)) ?_
  intro l _
  let X := (range (2^c+1)).filter fun x => l ≤ x ∧ x < l+2^(11-duration j c)
  let f := fun x : ℕ => (c,x)
  have cl : Cluster j c l (X.image f) := by
    intro e he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    exact ⟨tok x (mem_range.mp (mem_filter.mp hx).1),rfl,(mem_filter.mp hx).2⟩
  have h := cap cl
  rw [sum_image (show Function.Injective f from fun _ _ eq => (Prod.mk.inj eq).2).injOn] at h
  rw [←sum_filter]
  exact h

#print axioms priceStep
end

/-- Exact recurrence, with the remaining helpers as the recursion argument.
Reaching the final test pays one only for lengths at least four. -/
def value (n j : ℕ) : ℕ → ℕ → ℕ → ℚ
  | 0, b, _ => if 62 ≤ b ∧ 4 ≤ n then 1 else 0
  | r+1, b, p =>
    if 62 ≤ b then (if 4 ≤ n-(r+1) then 1 else 0)
    else min 1 (envelope n j (n-(r+1)) b p (fun z => value n j r z (b+1)))

private theorem rateNN (n j d : ℕ) (e : Token) : 0 ≤ rate n j d e := by
  let v := duration j e.1
  have lv : 7 ≤ v := by unfold v duration;omega
  have hv : v ≤ 11 := by unfold v duration;omega
  have nn : 0 ≤ unit 11 v := by interval_cases v <;> norm_num [unit]
  have lo : unit 11 v ≤ unit 9 v := by interval_cases v <;> norm_num [unit]
  have hi : unit 11 v ≤ unit 10 v := by interval_cases v <;> norm_num [unit]
  exact add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) nn) (sub_nonneg.mpr lo))
    (sub_nonneg.mpr hi)

private theorem valueNN (n j r b p : ℕ) : 0 ≤ value n j r b p := by
  cases r with
  | zero => rw [value];exact ite_nonneg zero_le_one le_rfl
  | succ r =>
    rw [value]
    refine ite_nonneg (ite_nonneg zero_le_one le_rfl) (le_min zero_le_one ?_)
    exact sum_nonneg fun _ _ => mul_nonneg (spacedNN _ _ _) (rateNN _ _ _ _)

def checked (n j : ℕ) : GroupTable n j where
  price d b p := value n j (n-d) b p
  nn _ _ _ := valueNN _ _ _ _ _
  close := by
    intro d b p hd lo hi
    cases eq : n-d with
    | zero => rw [value,if_pos ⟨hi,by omega⟩]
    | succ r => rw [value,if_pos hi,if_pos (by omega)]
  step := by
    intro d b p hd hb _
    have eq : n-d=n-(d+1)+1 := by omega
    have sch : value n j (n-d) b p =
        min 1 (envelope n j d b p (fun z => value n j (n-(d+1)) z (b+1))) := by
      rw [eq,value,if_neg (by omega),show n-(n-(d+1)+1)=d by omega]
    rw [sch]
    by_cases large : 1 ≤ envelope n j d b p (fun z => value n j (n-(d+1)) z (b+1))
    · exact Or.inl (le_min le_rfl large)
    right
    intro A g _ gn cap
    rw [min_eq_right (le_of_not_ge large)]
    exact priceStep _ A g gn cap

def multiplier (n j : ℕ) : ℚ := value n j n 0 0

theorem root (n j : ℕ) : (checked n j).price 0 0 0 = multiplier n j := rfl

#print axioms checked
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Narrow
