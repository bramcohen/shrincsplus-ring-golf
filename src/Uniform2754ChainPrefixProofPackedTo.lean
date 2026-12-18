import Alias29ContactsPairHomogeneous
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending
open Finset _root_.Alias29.Radix
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

def PackedTo (n : ℕ) (f : ℕ → ℕ) : Prop :=
  ∃ (S : Type) (_ : Fintype S) (w d : S → ℕ), (∀ i, d i ≤ n) ∧ ∀ x, f x = pack x w d

namespace PackedTo
variable {n m : ℕ} {f g : ℕ → ℕ}

theorem atom (a t : ℕ) (ht : t ≤ n) : PackedTo n (fun x => a*x^t) :=
  ⟨Unit,inferInstance,fun _ => a,fun _ => t,fun _ => ht,fun x => by simp [pack]⟩

theorem const (a n : ℕ) : PackedTo n (fun _ => a) := by
  simpa using atom a 0 (Nat.zero_le n)

theorem weaken (h : PackedTo n f) (e : n ≤ m) : PackedTo m f := by
  obtain ⟨S,F,w,d,h,u⟩ := h
  exact ⟨S,F,w,d,fun i => (h i).trans e,u⟩

theorem mul (hf : PackedTo n f) (hg : PackedTo m g) : PackedTo (n+m) (fun x => f x*g x) := by
  obtain ⟨S,F,w,d,h,u⟩ := hf
  obtain ⟨T,G,v,e,l,z⟩ := hg
  refine ⟨S × T,inferInstance,fun i => w i.1*v i.2,fun i => d i.1+e i.2,
    fun i => Nat.add_le_add (h _) (l _),fun x => ?_⟩
  dsimp only
  rw [u,z,pack,pack,pack,Fintype.sum_prod_type,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by rw [pow_add];ring

theorem addUp {I : Type} [Fintype I] (F : I → ℕ → ℕ) (h : ∀ i, PackedTo n (F i)) :
    PackedTo n (fun x => ∑ i, F i x) := by
  unfold PackedTo at h
  choose S inst w d small eq using h
  let : ∀ i, Fintype (S i) := inst
  refine ⟨Σ i,S i,inferInstance,fun i => w i.1 i.2,fun i => d i.1 i.2,
    fun i => small _ _,fun x => ?_⟩
  simp only [eq,pack,Fintype.sum_sigma]

theorem power (h : PackedTo n f) (k : ℕ) : PackedTo (n*k) (fun x => f x ^ k) := by
  induction k with
  | zero => simpa using const 1 0
  | succ k ih => simpa only [Nat.mul_succ,pow_succ] using ih.mul h

theorem factors {I : Type} [DecidableEq I] (s : Finset I) (F : I → ℕ → ℕ) (d : I → ℕ)
    (h : ∀ i, PackedTo (d i) (F i)) :
    PackedTo (∑ i ∈ s, d i) (fun x => ∏ i ∈ s, F i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using const 1 0
  | @insert a t ha ih =>
    simp only [sum_insert ha,prod_insert ha]
    exact (h a).mul ih

theorem read (h : PackedTo n f) {R : ℕ} (small : f 1 < R) (x : ℕ) :
    (f x:ℚ) = ∑ i ∈ range (n+1), (unpack R (f R) i:ℚ) * (x:ℚ)^i := by
  obtain ⟨S,F,w,d,h,u⟩ := h
  rw [u] at small
  rw [u,u,←unpackWeighted R (n+1) w d (fun i => Nat.lt_succ_of_le (h i)) small
    (fun i => (x:ℚ)^i)]
  simp [pack]

#print axioms read
end PackedTo
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending
