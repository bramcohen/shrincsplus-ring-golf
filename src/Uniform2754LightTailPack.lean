import Uniform2754LightCachedTable
import Uniform2754LightOptRow

/-! UNTESTED. The tail fields of a `LiveTable` read from optional packed rows. `TailPacks` holds one pair
(width, packed) and one length for each of the slots, extra and hits rows; `tableFromPacked` replaces each field of
`tableFromTags` by `optRow`, which reads a retained row by shift and mask and falls back to the computed field when the
width is zero or the index is past the length. `tableFromPacked_eq` shows the table is unchanged when each retained row
(positive width) reproduces its field on `n < L`; `tableFromPacked_zero` needs no check at all. No `sorry`. -/
namespace Uniform2754.LightNumericBill
open Uniform2754.LightPriceDigits Uniform2754.LightLiveFit

variable (q : Nat) (i : Fin 3) (d : Nat → JointStrip)

/-- Packed rows with lengths for the slots, extra and hits of one load and width. -/
structure TailPacks where
  slots : Nat × Nat
  extra : Nat × Nat
  hits : Nat × Nat
  lenSlots : Nat
  lenExtra : Nat
  lenHits : Nat

def tableFromPacked (tag : Nat → Nat → Nat) (P : TailPacks) : LiveTable :=
  let t := tableFromTags q i d tag
  { t with
    slots := optRow P.slots.1 P.slots.2 P.lenSlots t.slots
    extra := optRow P.extra.1 P.extra.2 P.lenExtra t.extra
    hits := optRow P.hits.1 P.hits.2 P.lenHits t.hits }

theorem tableFromPacked_eq (tag : Nat → Nat → Nat) (P : TailPacks)
    (hs : 0 < P.slots.1 → ∀ n, n < P.lenSlots →
      unpackFast P.slots.1 P.slots.2 n = (tableFromTags q i d tag).slots n)
    (he : 0 < P.extra.1 → ∀ n, n < P.lenExtra →
      unpackFast P.extra.1 P.extra.2 n = (tableFromTags q i d tag).extra n)
    (hh : 0 < P.hits.1 → ∀ n, n < P.lenHits →
      unpackFast P.hits.1 P.hits.2 n = (tableFromTags q i d tag).hits n) :
    tableFromPacked q i d tag P = tableFromTags q i d tag := by
  unfold tableFromPacked
  simp only [optRow_eq _ _ _ _ hs, optRow_eq _ _ _ _ he, optRow_eq _ _ _ _ hh]

def TailPacks.absent : TailPacks where
  slots := (0, 0)
  extra := (0, 0)
  hits := (0, 0)
  lenSlots := 0
  lenExtra := 0
  lenHits := 0

theorem tableFromPacked_zero (tag : Nat → Nat → Nat) :
    tableFromPacked q i d tag TailPacks.absent = tableFromTags q i d tag :=
  tableFromPacked_eq q i d tag _ (fun h => absurd h (Nat.lt_irrefl 0))
    (fun h => absurd h (Nat.lt_irrefl 0)) (fun h => absurd h (Nat.lt_irrefl 0))

#print axioms tableFromPacked_eq
#print axioms tableFromPacked_zero
end Uniform2754.LightNumericBill
