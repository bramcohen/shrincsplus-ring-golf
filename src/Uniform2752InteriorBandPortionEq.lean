import Uniform2752InteriorBandPortion
import Uniform2752InteriorBandRunFreq

/-! Prescribed weight counts are recovered exactly. A nonempty
prescription occurs after the empty entry used for the fee. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Parts
open Uniform2752InteriorBandTariff
set_option autoImplicit false

theorem counts (xs : List ℕ) (sorted : xs.Pairwise (· ≤ ·))
    (j : ℕ → ℕ) (le : ∀ b, j b ≤ xs.count b) (b : ℕ) :
    (portion (runs xs) j).count b = j b := by
  let rs := (runs xs).map fun p => (p.1,j p.1)
  have fst : rs.map Prod.fst = (runs xs).map Prod.fst := by simp [rs,Function.comp_def]
  have nd : (rs.map Prod.fst).Nodup := fst.symm ▸ nodup xs sorted
  have eq : expand rs = portion (runs xs) j := by simp [expand,rs,portion,List.flatMap_map]
  rw [← eq]
  by_cases h : b ∈ (runs xs).map Prod.fst
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    exact frequency nd (p := (p.1,j p.1)) (List.mem_map.mpr ⟨p,hp,rfl⟩)
  have missing : b ∉ expand rs := fun hb => h (fst ▸ weight_mem hb)
  have out : b ∉ xs := fun hb => h (weight_mem (rs := runs xs) (by rw [expand_runs]; exact hb))
  rw [List.count_eq_zero_of_not_mem missing]
  exact (Nat.eq_zero_of_le_zero ((le b).trans (List.count_eq_zero_of_not_mem out).le)).symm

theorem nonempty_item (xs : List ℕ) (sorted : xs.Pairwise (· ≤ ·))
    (j : ℕ → ℕ) (le : ∀ b, j b ≤ xs.count b) (nz : ∃ b, 0 < j b) :
    (portion (runs xs) j,((runs xs).map (factor (xs.foldl max 0) j)).prod) ∈
      (parts xs).drop 1 := by
  have mem := listed xs j (fun p hp => (le p.1).trans (exact_run xs sorted hp).le)
  have first := head xs
  obtain ⟨b,hb⟩ := nz
  have h := counts xs sorted j le b
  cases e : parts xs with
  | nil => simp [e] at mem
  | cons t ts =>
    rw [e,List.head?_cons,Option.some.injEq] at first
    rw [e,first] at mem
    rcases List.mem_cons.mp mem with eq|tail
    · rw [(Prod.mk.inj eq).1,List.count_nil] at h
      omega
    exact tail

#print axioms nonempty_item
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Parts
