import Uniform2752InteriorBandDigits
import Uniform2752InteriorBandLaneKeys

/-! Before extraction, the sum in unpackMax is exactly the
radix encoding of row evaluations over the shared column labels. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Lanes
open Uniform2752InteriorBandTariff
open Uniform2752InteriorBandPrice (Column bitLength prodAt)
set_option autoImplicit false

def bound (D : ℕ) (rows : List Row) :=
  rows.foldl (fun m r => max m (r.foldl (fun s kn => s + kn.2 * D^kn.1.length) 0)) 0

def value (ks : List Label) (x : List ℕ) (r : Row) :=
  (ks.map fun k => rget r k * prodAt x k).sum

def sum (C : Column) (x : List ℕ) :=
  C.pairs.foldl (fun s p => s + p.2 * prodAt x p.1) 0

private theorem fold {X : Type} (l : List X) (f : X → ℕ) (s : ℕ) :
    l.foldl (fun t x => t + f x) s = s + (l.map f).sum := by
  induction l generalizing s with
  | nil => simp
  | cons a l ih => rw [List.foldl_cons,ih,List.map_cons,List.sum_cons,add_assoc]

private theorem multiply (l : List ℕ) (n : ℕ) :
    l.sum * n = (l.map fun a => a*n).sum := by
  induction l <;> simp_all [add_mul]

theorem encoded (K : Consts) (rows : List Row) (x : List ℕ) :
    sum (pack K rows) x =
      encode (2^bitLength (bound K.unit rows)) (rows.map (value (labels rows) x)) := by
  let s := bitLength (bound K.unit rows)
  let coeff := fun k => rows.zipIdx.foldl
    (fun a p => a + (rget p.1 k <<< (p.2 * s))) 0
  change ((labels rows).map (fun k => (k,coeff k))).foldl
    (fun a p => a + p.2 * prodAt x p.1) 0 = encode (2^s) _
  rw [fold _ (fun p : Label × ℕ => p.2 * prodAt x p.1),zero_add,List.map_map]
  have h := sum_encode (2^s) rows (labels rows) (fun r k => rget r k * prodAt x k)
  refine Eq.trans ?_ h
  congr 1
  apply List.map_congr_left
  intro k _
  change coeff k * prodAt x k = _
  unfold coeff
  rw [fold _ (fun p : Row × ℕ => rget p.1 k <<< (p.2*s)),zero_add,multiply,List.map_map]
  have e := linear (2^s) rows (fun r => rget r k * prodAt x k) 0
  rw [pow_zero,one_mul] at e
  refine Eq.trans ?_ e
  congr 1
  apply List.map_congr_left
  intro p _
  simp only [Function.comp_apply,Nat.shiftLeft_eq,← pow_mul]
  rw [Nat.mul_comm p.2 s]
  ring

#print axioms encoded
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later.Lanes
