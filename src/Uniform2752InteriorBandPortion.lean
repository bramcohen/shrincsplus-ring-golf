import Uniform2752InteriorBandBinom

/-! Each feasible sub-multiset occurs in the tariff with the
product of binomial extension counts, retaining the top weight. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Parts
open Uniform2752InteriorBandTariff
set_option autoImplicit false

abbrev Runs := List (ℕ × ℕ)

def portion (rs : Runs) (j : ℕ → ℕ) :=
  rs.flatMap fun p => List.replicate (j p.1) p.1

def factor (r : ℕ) (j : ℕ → ℕ) (p : ℕ × ℕ) :=
  Nat.choose (available p.1 r - j p.1) (p.2 - j p.1)

def entry (r : ℕ) (rs : Runs) (hs : List ℕ) :=
  let J := (rs.zip hs).flatMap fun p => List.replicate p.2 p.1.1
  let n := (rs.zip hs).foldl (fun s p => s *
    binom (available p.1.1 r - p.2) (p.1.2 - p.2)) 1
  (J,n)

theorem eval_entry (r : ℕ) (rs : Runs) (j : ℕ → ℕ) :
    entry r rs (rs.map fun p => j p.1) =
      (portion rs j,(rs.map (factor r j)).prod) := by
  have e (s : ℕ) :
      (rs.zip (rs.map fun p => j p.1)).foldl (fun a p => a *
        binom (available p.1.1 r - p.2) (p.1.2 - p.2)) s = s * (rs.map (factor r j)).prod := by
    induction rs generalizing s with
    | nil => simp
    | cons p rs ih =>
      simp only [List.map_cons,List.zip_cons_cons,List.foldl_cons,List.prod_cons,ih]
      rw [exact_binom,mul_assoc]
      rfl
  unfold entry
  rw [e,one_mul]
  apply Prod.ext
  · dsimp only
    unfold portion
    clear e
    induction rs with
    | nil => rfl
    | cons p rs ih => simp [ih]
  rfl

theorem listed (xs : List ℕ) (j : ℕ → ℕ) (le : ∀ p ∈ runs xs, j p.1 ≤ p.2) :
    (portion (runs xs) j,((runs xs).map (factor (xs.foldl max 0) j)).prod) ∈ parts xs := by
  rw [← eval_entry]
  exact List.mem_map.mpr ⟨_,take_counts (runs xs) j le,rfl⟩

theorem head (xs : List ℕ) :
    (parts xs).head? = some ([],((runs xs).map (factor (xs.foldl max 0) (fun _ => 0))).prod) := by
  obtain ⟨rest,h⟩ := first_counts ((runs xs).map Prod.snd)
  have e : List.replicate ((runs xs).map Prod.snd).length 0 =
      (runs xs).map (fun _ => 0) := by simp
  rw [e] at h
  change (List.map (entry (xs.foldl max 0) (runs xs))
    (takes ((runs xs).map Prod.snd))).head? = _
  rw [h,List.map_cons,List.head?_cons,eval_entry _ _ (fun _ => 0)]
  simp [portion]

#print axioms listed
#print axioms head
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Parts
