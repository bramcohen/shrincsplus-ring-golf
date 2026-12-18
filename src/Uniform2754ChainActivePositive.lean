import Uniform2754ChainActiveWeighted
namespace Uniform2754.ChainActive
open Finset Short2755.Primary.RootGame.Alias29
open Reentry ChainBins Paired.ChainHistory Group
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
variable {H : Type} [Fintype H] [DecidableEq H] {u b : ℕ} {s : H → Kind} {P : Finset H}

def weightedMatrix (u b : ℕ) (s : H → Kind) (P : Finset H) (x : ↥P) (f : Profile) : Matrix :=
  fun a c j => ∑ k : Pick u b s P,
    if counts k .one=a ∧ counts k .two=c then columns k false false 0 j * boost k x f else 0

theorem weightedSigned (u b : ℕ) (s : H → Kind) (P : Finset H) (x : ↥P) (f : Profile)
    {n m : ℕ} (hn : centers s P=n) (hm : P.card=n+m) (a c j : ℕ) :
    signed P.card n (roleGrid u b s P x f) a c j = (weightedMatrix u b s P x f a c (j+1):ℤ) := by
  have p : ((signed P.card n (roleGrid u b s P x f) a c j):ℚ) =
      (weightedMatrix u b s P x f a c (j+1):ℚ) := by
    have e : ((signed P.card n (roleGrid u b s P x f) a c j):ℚ) =
        retainedBill P.card n (fun S a c j => (roleGrid u b s P x f S a c j:ℚ)) a c j := by
      simp [signed,retainedBill,signs]
    rw [e]
    unfold retainedBill
    simp_rw [weightedSweep]
    rw [signsSum,distribute]
    simp only [weightedMatrix,Nat.cast_sum]
    apply sum_congr rfl
    intro k _
    by_cases h : counts k .one=a ∧ counts k .two=c
    · obtain ⟨rfl,rfl⟩ := h
      simp only [and_self,if_true,singleMask,keepShape k hn hm]
      by_cases z : retained (runs k) <;> simp [z,columns,raw,rank]
    simp [h,signs]
  exact_mod_cast p

theorem weightedTotal (u b : ℕ) (s : H → Kind) (P : Finset H) (x : ↥P) (f : Profile)
    (a c : ℕ) :
    (∑ j ∈ range 12, roleGrid u b s P x f ∅ a c j) =
      ((weightedMatrix u b s P x f a c 0 + ∑ j ∈ range 12,
        weightedMatrix u b s P x f a c (j+1):ℕ):ℤ) := by
  have h : weightedMatrix u b s P x f a c 0 + (∑ j ∈ range 12,
      weightedMatrix u b s P x f a c (j+1)) =
      ∑ j ∈ range 12, ∑ k : Pick u b s P,
        if counts k .one=a ∧ counts k .two=c then raw k false false 0 j * boost k x f else 0 := by
    unfold weightedMatrix
    simp_rw [sum_comm (s:=range 12) (t:=univ)]
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro k _
    by_cases e : counts k .one=a ∧ counts k .two=c
    · simp only [if_pos e,←sum_mul,←add_mul,columnTotal]
    simp [e]
  rw [h]
  apply Int.cast_injective (α:=ℚ)
  simp [Int.cast_sum,weightedSweep,Nat.cast_sum]

theorem weightedCheck (u b : ℕ) (s : H → Kind) (P : Finset H) (x : ↥P) (f : Profile)
    {n m : ℕ} (hn : centers s P=n) (hm : P.card=n+m) :
    Checked (n+m) n (roleGrid u b s P x f) (weightedMatrix u b s P x f) := by
  rw [←hm]
  exact fun a c _ => ⟨weightedTotal ..,fun j _ => weightedSigned u b s P x f hn hm a c j⟩

#print axioms weightedCheck
end
end Uniform2754.ChainActive
