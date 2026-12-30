import Uniform2752InteriorBandPrice

/-! The fee terms of a tariff with equal terms merged (their multiplicities
added). `price_merge`: the price is unchanged. A tariff of load 21 has 1,224
fee terms and 93 distinct ones. -/

namespace Uniform2752InteriorBandFeeMerge
open Uniform2752InteriorBandPrice
set_option autoImplicit false

/-- The value of one fee term at the shape prices `v`, as in `price`. -/
def feeVal (v : List Nat) (f : Fee) : Nat := f.2 * prodAt v f.1.1 * (v.getD f.1.2.1 0) ^ f.1.2.2

/-- Add one term to a list of distinct terms. -/
def ins (f : Fee) : List Fee → List Fee
  | [] => [f]
  | g :: r => if f.1 = g.1 then (g.1, g.2 + f.2) :: r else g :: ins f r

def merge (fs : List Fee) : List Fee := fs.foldl (fun acc f => ins f acc) []

theorem sum_ins (v : List Nat) (f : Fee) : ∀ acc : List Fee,
    ((ins f acc).map (feeVal v)).sum = (acc.map (feeVal v)).sum + feeVal v f := by
  intro acc
  induction acc with
  | nil => simp [ins]
  | cons g r ih =>
    unfold ins
    split
    · rename_i h
      simp only [List.map_cons, List.sum_cons, feeVal, h, Nat.add_mul]
      omega
    · simp only [List.map_cons, List.sum_cons, ih]
      omega

theorem sum_merge_aux (v : List Nat) : ∀ (fs acc : List Fee),
    ((fs.foldl (fun acc f => ins f acc) acc).map (feeVal v)).sum = (acc.map (feeVal v)).sum + (fs.map (feeVal v)).sum := by
  intro fs
  induction fs with
  | nil => intro acc; simp
  | cons f fs ih =>
    intro acc
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih, sum_ins]
    omega

theorem foldl_sum (v : List Nat) : ∀ (fs : List Fee) (s : Nat),
    fs.foldl (fun s f => s + f.2 * prodAt v f.1.1 * (v.getD f.1.2.1 0) ^ f.1.2.2) s = s + (fs.map (feeVal v)).sum := by
  intro fs
  induction fs with
  | nil => intro s; simp
  | cons f fs ih =>
    intro s
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih]
    simp only [feeVal]
    omega

theorem fees_merge (v : List Nat) (fs : List Fee) :
    (merge fs).foldl (fun s f => s + f.2 * prodAt v f.1.1 * (v.getD f.1.2.1 0) ^ f.1.2.2) 0 =
      fs.foldl (fun s f => s + f.2 * prodAt v f.1.1 * (v.getD f.1.2.1 0) ^ f.1.2.2) 0 := by
  rw [foldl_sum, foldl_sum, merge, sum_merge_aux]
  simp

/-- A tariff with its fee terms merged. -/
def mergeT (T : Tariff) : Tariff := ⟨merge T.fees, T.columns⟩

theorem price_merge (K : Consts) (T : Tariff) (y : List Nat) : price K (mergeT T) y = price K T y := by
  unfold price mergeT
  dsimp only
  rw [fees_merge]

/-- With a literal `M` of the merged terms. -/
theorem price_lit (K : Consts) (T : Tariff) (M : List Fee) (h : merge T.fees = M) (y : List Nat) :
    price K ⟨M, T.columns⟩ y = price K T y := by
  rw [← h]
  exact price_merge K T y

end Uniform2752InteriorBandFeeMerge
