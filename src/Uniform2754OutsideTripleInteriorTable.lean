import Uniform2754OutsideTripleInteriorDual
import Uniform2754OutsideTripleInteriorSpacing
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Narrow
open Finset Interior.Schedule
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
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
