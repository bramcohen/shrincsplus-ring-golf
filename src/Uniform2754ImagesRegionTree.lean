import Uniform2754ImagesRegionOwner
namespace Uniform2754.Calls.Wire.Opening
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 5500
set_option exponentiation.threshold 600
variable (h g : Table) (w : Width) (p : Place) (x : Bases)
theorem sameBranch (xs : RowsSpec) (j : ℕ) (ht : xs.length ≤ 5)
    (hj : (j+1)*2^xs.length ≤ 64)
    (e : ∀ i, below p xs.length j (physical i) → h i = g i) :
    directList w p x h xs j = directList w p x g xs j ∧
      ∀ t, demands w p x h xs j t = demands w p x g xs j t := by
  induction xs generalizing j with
  | nil =>
    simp only [List.length_nil,pow_zero,mul_one] at hj
    have eq : Fin.ofNat 64 j = ⟨j,by omega⟩ := Fin.ext (Nat.mod_eq_of_lt hj)
    refine ⟨?_,fun _ => rfl⟩
    rw [directList,directList,eq]
    exact congrArg labels (funext fun k => sameOwner h g w p ⟨j,hj⟩ _ k
      (fun i hi => e i (At.base (p:=p) (k:=physical i) (o:=⟨j,hj⟩) (.inl hi)).inside))
  | cons bn xs ih =>
    obtain ⟨b,n⟩ := bn
    simp only [List.length_cons,Nat.pow_succ,←Nat.mul_assoc] at hj
    have eq : (2*j+1+1)*2^xs.length = (j+1)*2^xs.length*2 := by ring
    have k : (2*j+1)*2^xs.length ≤ (2*j+1+1)*2^xs.length :=
      Nat.mul_le_mul_right _ (Nat.le_succ _)
    have jj : j < 32 := by have := Nat.le_mul_of_pos_right (j+1) (Nat.two_pow_pos xs.length);omega
    have hl : xs.length < 5 := by simp at ht;omega
    obtain ⟨l,c⟩ := ih (2*j) (by omega) (by omega) (fun i hi => e i (kids_parent (.inl hi)))
    obtain ⟨r,d⟩ := ih (2*j+1) (by omega) (by omega) (fun i hi => e i (kids_parent (.inr hi)))
    have s := sameChannel h g p (.merge ⟨xs.length,hl⟩ ⟨j,jj⟩)
      (fun i hi => e i (At.join hi).inside)
    have a : Fin.ofNat 5 xs.length = ⟨xs.length,hl⟩ := Fin.ext (Nat.mod_eq_of_lt hl)
    have z : Fin.ofNat 32 j = ⟨j,jj⟩ := Fin.ext (Nat.mod_eq_of_lt jj)
    constructor
    · simp only [directList,l,r,a,z,s]
    · intro t; simp only [demands,l,r,c,d]
#print axioms sameBranch
end
end Uniform2754.Calls.Wire.Opening
