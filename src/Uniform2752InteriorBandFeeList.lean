import Uniform2752InteriorBandFeeSum
import Uniform2752InteriorBandTariff

/-! Flatten the integer fee computation into one sum per listed
polynomial entry. This uses the actual fee terms of the tariff. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Fees
open Uniform2752InteriorBandTariff
open Uniform2752InteriorBandPrice (Fee Tariff prodAt)
set_option autoImplicit false

abbrev Raw := List ℕ × ℕ

def multiplicity (u : ℕ) (t : Raw) :=
  t.2 * u ^ (4 - t.1.length) * (((parts t.1).head?.map Prod.snd).getD 0)

def line (u : ℕ) (t : Raw) :=
  let ks := t.1.map code
  entry (multiplicity u t) (ks.filter (6 ≤ ·)) (ks.filter (· < 6))

private theorem zip_map {X Y Z : Type} (l : List X) (f : X → Y) (g : X → Z) :
    (l.map f).zip (l.map g) = l.map fun a => (f a,g a) := by
  induction l <;> simp_all

theorem fees (K : Consts) (q left : ℕ) :
    (tariff K q left).fees = (polynomial K q left).flatMap (line K.unit) := by
  unfold tariff
  dsimp only
  rw [zip_map,List.flatMap_map]
  rfl

def sumFees (v : List ℕ) (T : Tariff) :=
  T.fees.foldl (fun s f => s + eval v f) 0

def amount (u : ℕ) (v : List ℕ) (t : Raw) := ((line u t).map (eval v)).sum

theorem fees_total (K : Consts) (q left : ℕ) (v : List ℕ) :
    sumFees v (tariff K q left) =
      ((polynomial K q left).map (amount K.unit v)).sum := by
  have fold (l : List Fee) (a : ℕ) :
      l.foldl (fun s f => s + eval v f) a = a + (l.map (eval v)).sum := by
    induction l generalizing a <;> simp_all [add_assoc]
  rw [sumFees,fold,zero_add,fees]
  generalize polynomial K q left = T
  induction T with
  | nil => rfl
  | cons t T ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons]
    rfl

theorem amount_ge (u : ℕ) (v : List ℕ) (t : Raw) (size : t.1.length ≤ 4) :
    12 * multiplicity u t * prodAt v (t.1.map code) ≤ amount u v t := by
  rw [split_product,← mul_assoc (12 * multiplicity u t)]
  exact entry_bound _ _ _ _ ((List.length_filter_le _ _).trans (by simpa using size))

#print axioms fees_total
#print axioms amount_ge
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Fees
