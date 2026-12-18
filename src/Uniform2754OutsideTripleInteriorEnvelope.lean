import Uniform2754OutsideTripleInteriorDual
import Uniform2754OutsideTripleInteriorSpacing
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Narrow
open Finset Interior.Schedule
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000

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
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Narrow
