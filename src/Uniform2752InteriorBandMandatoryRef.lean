import Uniform2752InteriorBandCapsRef

/-! The signed maximum in a reference menu gives a lower bound
on physical demand after the endpoint allowance. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
open Finset
open Uniform2752InteriorBandSieveShortRef (ceildivI mandatory capsOf)
set_option autoImplicit false

theorem ceil_le {a b x y d : ℕ} (ha : a ≤ x) (hb : y ≤ b) (hd : 0 < d) :
    ceildivI ((a : ℤ) - b) d ≤ (((x-y+(d-1))/d : ℕ) : ℤ) := by
  rw [ceildivI,Int.natCast_ediv]
  exact Int.ediv_le_ediv (by omega) (by omega)

private theorem scan_le (xs : List ℤ) (c : ℤ) (hc : 0 ≤ c)
    (each : ∀ x ∈ xs, x ≤ c) : xs.tail.foldl max (xs.headD 0) ≤ c := by
  have aux (l : List ℤ) (a : ℤ) (ha : a ≤ c) (h : ∀ x ∈ l, x ≤ c) :
      l.foldl max a ≤ c := by
    induction l generalizing a with
    | nil => exact ha
    | cons x l ih => exact ih _ (max_le ha (h x (by simp))) (fun y hy => h y (by simp [hy]))
  cases xs with
  | nil => exact hc
  | cons x l => exact aux l x (each x (by simp)) fun y hy => each y (by simp [hy])

theorem mandatory_le {q : ℕ} (hq : q ≤ 28) (K : ℕ → ℕ) (img : List ℕ)
    (actual : ℕ → ℕ) (bound : ∀ k < 5, img.getD k 0 ≤ actual (k+2)) (e : ℕ) :
    (mandatory (capsOf q K) img e).toNat ≤ demand K q actual - 4*e := by
  let v := (List.range 5).map fun k =>
    ceildivI ((img.getD k 0 : ℤ) - (capsOf q K).getD k 0) (2^(k+2))
  have hi : v.tail.foldl max (v.headD 0) ≤ (demand K q actual : ℤ) := by
    apply scan_le _ _ (by omega)
    intro x hx
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hx
    have lt := List.mem_range.mp hk
    refine (ceil_le (bound k lt) (cap_le hq K lt) (by positivity)).trans ?_
    exact Int.ofNat_le.mpr (le_sup (f := fun h =>
      (actual h - cap K q h + (2^h-1))/2^h) (mem_Icc.mpr (by omega : 2 ≤ k+2 ∧ k+2 ≤ 6)))
  change (v.tail.foldl max (v.headD 0) - 4*(e : ℤ)).toNat ≤ _
  omega

#print axioms mandatory_le
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
