import Alias29ContactsPairProjectedCode
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset _root_.Alias29.CDF _root_.Alias29.Transform
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 11000

def projectTotal (b : ℕ) (G : ℕ → ℕ → ℕ → ℕ → ℤ) :=
  _root_.Alias29.Transform.total (fun x => _root_.Alias29.Transform.total (fun y => _root_.Alias29.Transform.total (fun z => _root_.Alias29.Transform.total (fun w =>
    let c := fastMass b x y z w
    if c=0 then 0 else (c:ℤ)*G x y z w) 10) 10) 10) 10

theorem projectFast (b : ℕ) (F : Quad → Masks.Mask → ℤ) (G : ℕ → ℕ → ℕ → ℕ → ℤ)
    (h : ∀ t : Quad, (∀ i,t i≤9) → F t (markSlot b t) = G (t 0) (t 1) (t 2) (t 3)) :
    (∑ y : Fin (radix b), ∑ x : Masks.Mask, F (testRank b y x) x) =
      projectTotal b G := by
  let f : Quad → ℤ := fun t =>
    let c := fastMass b (t 0) (t 1) (t 2) (t 3)
    if c=0 then 0 else (c:ℤ)*G (t 0) (t 1) (t 2) (t 3)
  rw [projectSum]
  apply Eq.trans (b:=cube 9 4 f)
  · rw [grid,grid]
    apply sum_congr rfl
    intro v _
    let t : Quad := fun i => (v i).val
    have a : ∀ i,t i≤9 := fun i => Nat.le_of_lt_succ (v i).isLt
    change (projectMass b t:ℤ)*F t (markSlot b t) = f t
    rw [projectMassEq b t a,h t a]
    simp only [f]
    split
    · rename_i hc;rw [hc];simp
    rfl
  rfl
theorem projectBounded (b : ℕ) (F : Quad → Masks.Mask → ℤ) (G : ℕ → ℕ → ℕ → ℕ → ℤ)
    (h : ∀ t : Quad, (∀ i,t i≤cap b+1) → F t (markSlot b t) = G (t 0) (t 1) (t 2) (t 3)) :
    (∑ y : Fin (radix b), ∑ x : Masks.Mask, F (testRank b y x) x) =
      projectTotal b G := by
  rw [←projectFast b (fun t _ => G (t 0) (t 1) (t 2) (t 3)) G (fun _ _ => rfl)]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  have e : markSlot b (testRank b y x) = x := markProject b (y,x)
  simpa only [e] using h _ (testBound b y x)
#print axioms projectFast
#print axioms projectBounded
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
