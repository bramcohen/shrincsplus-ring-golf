import Uniform2754ChainActiveThreshold
namespace Uniform2754.ChainActive
open Finset Short2755.Primary.RootGame.Alias29
open Reentry ChainBins Paired.ChainHistory Group
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000

def signs (f : Finset ℕ → ℚ) :=
  f ∅ - f {1} - f {2} - f {3} + f {1,2} + f {1,3} + f {2,3} - f {1,2,3}

theorem signsSum {J : Type} [Fintype J] (f : Finset ℕ → J → ℚ) :
    signs (fun S => ∑ j, f S j) = ∑ j, signs (fun S => f S j) := by
  simp only [signs,sum_add_distrib,sum_sub_distrib]

theorem singleMask {J : Type} (r : J → Run) (x : ℚ) :
    signs (fun S => (∏ e ∈ S, vacantAt r e)*x) = maskSum r*x := by
  norm_num [signs,maskSum]
  ring

theorem distribute {J : Type} [Fintype J] (p : Prop) [Decidable p] (f : J → ℚ) :
    (if p then ∑ j, f j else 0) = ∑ j, if p then f j else 0 := by
  by_cases h : p <;> simp [h]

-- Output labels encode the coefficient of the two duration variables.
local instance kindFinite : Fintype Kind :=
  ⟨{.center,.one,.two,.fresh,.older,.free},by intro c;cases c <;> simp⟩

abbrev MaskTable := Finset ℕ → ℕ → ℕ → ℕ → ℚ

variable {H : Type} [Fintype H] [DecidableEq H] {u b : ℕ} {s : H → Kind} {P : Finset H}

def sweep (u b : ℕ) (s : H → Kind) (P : Finset H) (sw sh : Bool) (d : Fin 4) : MaskTable :=
  fun S a c j => ∑ y : ↥P → Kind, if population y .one=a ∧ population y .two=c then
    transformed u b (fun x : ↥P => s x.val) sw sh d S y j else 0

theorem sweepEq (u b : ℕ) (s : H → Kind) (P : Finset H) (sw sh : Bool) (d : Fin 4)
    (S : Finset ℕ) (a c j : ℕ) :
    sweep u b s P sw sh d S a c j =
      ∑ k : Pick u b s P, if counts k .one=a ∧ counts k .two=c then
        (∏ e ∈ S, vacantAt (runs k) e)*(raw k sw sh d j:ℚ) else 0 := by
  unfold sweep
  simp_rw [rankTransform,distribute]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [sum_eq_single_of_mem (out k) (mem_univ _)]
  · simp [counts];rfl
  intro y _ h
  simp [Ne.symm h]

def retainedBill (size n : ℕ) (f : MaskTable) (a c j : ℕ) :=
  if 0<n ∧ 0<size-a-c then signs (fun S => f S a c j) else 0

theorem keepShape (k : Pick u b s P) {n m : ℕ} (hn : centers s P=n) (hm : P.card=n+m)
    (x : ℚ) :
    (if 0<n ∧ 0<P.card-counts k .one-counts k .two then maskSum (runs k)*x else 0) =
      if retained (runs k) then x else 0 := by
  have e := pattern k hn hm
  have r := (conservation k).1
  have z : P.card-counts k .one-counts k .two = counts k .center := by omega
  have h := congrArg (fun y => y*x) (keepEq (runs k))
  simp only [z,←e.2.1,←e.2.2]
  simpa [ChainBins.keep,ite_mul] using h

theorem retainedEq (u b : ℕ) (s : H → Kind) (P : Finset H) (sw sh : Bool) (d : Fin 4)
    {n m : ℕ} (hn : centers s P=n) (hm : P.card=n+m) (a c j : ℕ) :
    retainedBill P.card n (sweep u b s P sw sh d) a c j =
      (matrix u b s P sw sh d a c (j+1):ℚ) := by
  unfold retainedBill
  simp_rw [sweepEq]
  rw [signsSum,distribute]
  simp only [matrix,Nat.cast_sum]
  apply sum_congr rfl
  intro k _
  by_cases h : counts k .one=a ∧ counts k .two=c
  · obtain ⟨rfl,rfl⟩ := h
    simp only [and_self,if_true,singleMask,keepShape k hn hm]
    by_cases z : retained (runs k) <;> simp [z,columns,raw,rank]
  simp [h,signs]

#print axioms retainedEq
end
end Uniform2754.ChainActive
