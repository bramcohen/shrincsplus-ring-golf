import Uniform2754IncompleteD1MaskRoute

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def routeInsert (a : ℕ) : List ℕ → List ℕ
  | [] => [a]
  | b::bs => if a ≤ b then a::b::bs else b::routeInsert a bs

def routeSort : List ℕ → List ℕ
  | [] => []
  | a::as => routeInsert a (routeSort as)

theorem routeInsertPerm (a : ℕ) (bs : List ℕ) : (routeInsert a bs).Perm (a::bs) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [routeInsert]
    split
    · rfl
    exact (ih.cons b).trans (List.Perm.swap _ _ _)

theorem routeInsertOrder (a : ℕ) {bs : List ℕ} (h : bs.Pairwise (· ≤ ·)) :
    (routeInsert a bs).Pairwise (· ≤ ·) := by
  induction bs with
  | nil => simp [routeInsert]
  | cons b bs ih =>
    rw [List.pairwise_cons] at h
    rw [routeInsert]
    split
    · rename_i le
      rw [List.pairwise_cons,List.pairwise_cons]
      refine ⟨?_,h⟩
      intro x mem
      rcases List.mem_cons.mp mem with rfl|hx
      · exact le
      exact le.trans (h.1 x hx)
    rename_i gt
    rw [List.pairwise_cons]
    refine ⟨?_,ih h.2⟩
    intro x hx
    rcases List.mem_cons.mp ((routeInsertPerm a bs).mem_iff.mp hx) with rfl|mem
    · omega
    exact h.1 x mem

theorem routeSortEq (ms : List ℕ) : routeSort ms = ms.mergeSort := by
  have h : (routeSort ms).Pairwise (· ≤ ·) ∧ (routeSort ms).Perm ms := by
    induction ms with
    | nil => simp [routeSort]
    | cons a xs ih =>
      rw [routeSort]
      exact ⟨routeInsertOrder a ih.1,(routeInsertPerm a _).trans (ih.2.cons a)⟩
  have sorted : ms.mergeSort.Pairwise (· ≤ ·) := by
    simpa using List.pairwise_mergeSort (le:=fun a b : ℕ => decide (a ≤ b))
      (by simp; intros; omega) (by simp; intros; omega) ms
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ => Nat.le_antisymm h₁ h₂)
    h.1 sorted (h.2.trans (List.mergeSort_perm _ _).symm)

def routeSorted (m : Marks) : Marks := ⟨routeSort m.active,routeSort m.retired⟩

theorem routeSortedEq (m : Marks) : routeSorted m = m.sort := by
  simp [routeSorted,Marks.sort,routeSortEq]

#print axioms routeSortedEq
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
