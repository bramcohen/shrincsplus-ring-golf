import Uniform2752InteriorBandTariff
import Mathlib

/-! Every enumerated small-key tuple is sorted and fits the degree. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Loop
open Uniform2752InteriorBandTariff
set_option autoImplicit false

theorem from_cwr (f : ℕ) (ts : List ℕ) (n : ℕ) (ord : ts.Pairwise (· ≤ ·))
    {xs : List ℕ} (mem : xs ∈ cwrAux f ts n) :
    xs.length = n ∧ xs.Pairwise (· ≤ ·) ∧ ∀ x ∈ xs, x ∈ ts := by
  induction f generalizing ts n xs with
  | zero => simp [cwrAux] at mem
  | succ f ih =>
    cases n with
    | zero =>
      simp [cwrAux] at mem
      simp [mem]
    | succ n =>
      cases ts with
      | nil => simp [cwrAux] at mem
      | cons t ts =>
        rw [cwrAux,List.mem_append] at mem
        obtain ⟨low,tail⟩ := List.pairwise_cons.mp ord
        rcases mem with front|back
        · obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp front
          obtain ⟨len,sorted,pool⟩ := ih _ _ (List.pairwise_cons.mpr ⟨low,tail⟩) hy
          refine ⟨by simp [len],List.pairwise_cons.mpr ⟨?_,sorted⟩,?_⟩
          · intro y h
            rcases List.mem_cons.mp (pool y h) with rfl|mem
            · exact le_rfl
            exact low y mem
          intro y h
          rcases List.mem_cons.mp h with rfl|h
          · exact List.mem_cons_self
          exact pool y h
        obtain ⟨len,sorted,pool⟩ := ih _ _ tail back
        exact ⟨len,sorted,fun y h => List.mem_cons_of_mem _ (pool y h)⟩

theorem from_small (d : ℕ) {t : List ℕ × ℕ} (mem : t ∈ small d) :
    t.1.length ≤ d ∧ t.1.Pairwise (· ≤ ·) ∧ ∀ x ∈ t.1, x ∈ [1,2,4,8,16,32] := by
  unfold small at mem
  split at mem
  · simp only [List.mem_singleton] at mem
    simp [mem]
  obtain ⟨k,hk,h⟩ := List.mem_flatMap.mp mem
  obtain ⟨J,hJ,rfl⟩ := List.mem_map.mp h
  obtain ⟨len,ord,pool⟩ := from_cwr _ [1,2,4,8,16,32] (k+1) (by decide)
    (List.mem_filter.mp hJ).1
  exact ⟨len.le.trans (List.mem_range.mp hk),ord,pool⟩

#print axioms from_small
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Loop
