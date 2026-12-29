import Uniform2752InteriorBandLanePack

/-! The maximum computed by unpackMax dominates any lane which
fits along with the other entries of the packed column. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Lanes
open Uniform2752InteriorBandTariff
open Uniform2752InteriorBandPrice (unpackMax bitLength)
set_option autoImplicit false

private theorem maximum (l : List ℕ) (f : ℕ → ℕ) (i : ℕ) (hi : i ∈ l) :
    f i ≤ l.foldl (fun m j => max m (f j)) 0 := by
  suffices h : ∀ a, a ≤ l.foldl (fun m j => max m (f j)) a ∧
      ∀ j ∈ l, f j ≤ l.foldl (fun m j => max m (f j)) a from (h 0).2 i hi
  clear hi
  induction l with
  | nil => simp
  | cons j l ih =>
    intro a
    rw [List.foldl_cons]
    obtain ⟨le,all⟩ := ih (max a (f j))
    refine ⟨by omega,?_⟩
    intro k hk
    rcases List.mem_cons.mp hk with rfl|h
    · omega
    exact all k h

theorem lane (K : Consts) (rows : List Row) (x : List ℕ)
    (fits : ∀ r ∈ rows, value (labels rows) x r < 2^bitLength (bound K.unit rows))
    {r : Row} (mem : r ∈ rows) : value (labels rows) x r ≤ unpackMax (pack K rows) x := by
  let s := bitLength (bound K.unit rows)
  let vals := rows.map (value (labels rows) x)
  have all : ∀ a ∈ vals, a < 2^s := by
    intro a ha
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
    exact fits p hp
  obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp mem
  have take := digit (2^s) vals all i (by simpa [vals] using hi)
  have found := maximum (List.range rows.length)
    (fun j => (sum (pack K rows) x >>> (s*j)) % 2^s) i (List.mem_range.mpr hi)
  refine le_trans (le_of_eq ?_) found
  rw [Nat.shiftRight_eq_div_pow,encoded,pow_mul,take]
  simp [vals,e]

#print axioms lane
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Lanes
