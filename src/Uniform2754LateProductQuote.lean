import Uniform2754LateProductEncode
import Uniform2754LateIncompleteTariff

namespace Uniform2754.LateProduct
open Short2755.Primary.RootGame.Alias29.Reentry
open Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Census.PolynomialPrice
open Paired.Forest.Single.Prefix.Mixed.Ending.PacketCounts

theorem read_packed (n : ℕ) (xs : List ℕ) (hn : xs.length ≤ 28)
    (h : ∀ a ∈ xs, a ≤ 8) (d : ℕ) (hd : d ≤ n) :
    readRow (rows n xs) d = d.factorial * Digits.get (2^96) (encodeWeights xs) d := by
  induction xs generalizing d with
  | nil =>
    change readRow (row n fun i => if i=0 then 1 else 0) d = _
    rw [readEq hd]
    cases d with
    | zero => decide
    | succ d =>
      rw [encodeWeights,Digits.succ,show 1/2^96 = (0:ℕ) by decide]
      simp [Digits.get]
  | cons a xs ih =>
    have hh : ∀ x ∈ xs, x ≤ 8 := fun x hx => h x (List.mem_cons_of_mem _ hx)
    rw [List.length_cons] at hn
    change readRow (row n (nstep a (readRow (rows n xs)))) d = _
    rw [readEq hd,nstep,ih (by omega) hh d hd,ih (by omega) hh (d-1) (by omega),
      encode_step a xs (h a (by simp)) hn (encode_bound xs (by omega) hh)]
    cases d with
    | zero => simp [prior]
    | succ d =>
      rw [Nat.factorial_succ,prior,Nat.add_sub_cancel]
      ring

theorem price_snoc (xs : List ℕ) (v : ℕ) :
    priceMax (xs ++ [v]) = max (priceMax xs) v := by
  unfold priceMax
  induction xs with
  | nil => simp
  | cons a xs ih => rw [List.cons_append,List.foldr_cons,List.foldr_cons,ih,max_assoc]

theorem price_fold (v : ℕ → ℕ) (x : ℕ) (r : ℕ) :
    priceMax ((List.range r).map (fun d =>
      tick (v d) (2^176) (d.factorial * Digits.get (2^96) x d) d)) = scanPrice v x r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [List.range_succ,List.map_append,List.map_singleton,price_snoc,ih,scanPrice]
    rfl

theorem rawPrice_eq (n u c h m a : ℕ) (hn : n ≤ 28) :
    tariff n u c h m a = rawPrice n u c h m a := by
  let xs := weightList n h m a
  have len : xs.length ≤ 28 := by simpa [xs,weightList] using hn
  have small : ∀ x ∈ xs, x ≤ 8 := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    split_ifs <;> decide
  unfold rawPrice
  rw [← price_fold]
  change priceMax ((List.range (n+1)).map (fun d =>
    tick (V n u c d) (2^176) (readRow (rows n xs) d) d)) = _
  apply congrArg priceMax
  apply List.map_congr_left
  intro d hd
  rw [read_packed n xs len small d (Nat.le_of_lt_succ (List.mem_range.mp hd))]

#print axioms rawPrice_eq
end Uniform2754.LateProduct
