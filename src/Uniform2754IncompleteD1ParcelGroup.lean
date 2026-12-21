import Uniform2754IncompleteD1ParcelBill

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

set_option Elab.async false

def parcelKey (p : Parcel) : ℕ :=
  let s := p.dest
  (((((s.group * 32 + s.flags) * 2 + s.pending.toNat) * 32 + s.count) *
    32 + s.center) * 8 + p.active)

def addParcel (p : Parcel) : List (List Parcel) → List (List Parcel)
  | [] => [[p]]
  | [] :: rest => [p] :: rest
  | (q :: qs) :: rest =>
    if parcelKey p = parcelKey q then (p :: q :: qs) :: rest
    else [p] :: (q :: qs) :: rest

-- Structural recursion keeps grouping reducible in kernel checks.
def parcelRadix : ℕ → List Parcel → List Parcel
  | 0, xs => xs
  | _+1, [] => []
  | _+1, [p] => [p]
  | n+1, p :: q :: tail =>
    let xs := p :: q :: tail
    let test := fun x => (parcelKey x).testBit n
    parcelRadix n (xs.filter test) ++ parcelRadix n (xs.filter fun x => !test x)

theorem parcelRadixPerm (n : ℕ) (xs : List Parcel) : (parcelRadix n xs).Perm xs := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    match xs with
    | [] => rfl
    | [_] => rfl
    | p :: q :: tail =>
      rw [parcelRadix]
      exact ((ih _).append (ih _)).trans (List.filter_append_perm _ _)

def groupParcels (xs : List Parcel) :=
  (parcelRadix 22 xs).foldr addParcel []

theorem flattenAddParcel (p : Parcel) (ys : List (List Parcel)) :
    (addParcel p ys).flatten = p :: ys.flatten := by
  cases ys with
  | nil => rfl
  | cons y ys =>
    cases y with
    | nil => rfl
    | cons q qs => rw [addParcel]; split <;> rfl

theorem flattenParcels (xs : List Parcel) :
    (xs.foldr addParcel []).flatten = xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih => rw [List.foldr_cons,flattenAddParcel,ih]

theorem groupPerm (xs : List Parcel) : (groupParcels xs).flatten.Perm xs := by
  rw [groupParcels,flattenParcels]
  exact parcelRadixPerm _ _

#print axioms groupPerm
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
