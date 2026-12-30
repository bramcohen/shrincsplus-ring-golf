import SignDirectList2752

namespace Uniform2752.GiveUp.LogRows
open Alias29.Shortage (Ans)
open Alias29.SignRetry (exhausted)
open Alias29.SearchCost (lost)
open Uniform2752.CountScreen (data newCT)
open Uniform2752.Reuse.Mask (unitPolicy)
open DirectRows (listSeries strictHit matchOffer refusal)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

def offers : ℕ → ℕ
  | 0 => 1150000
  | 1 => 1100000
  | i => (data i).offers

def children : ℕ → List ℕ
  | 0 => [12250,2640,1250]
  | 1 => [11800,2540]
  | _ => []

theorem priced_le (i : Fin 4) : (data i.val).offers ≤ offers i.val := by
  fin_cases i <;> decide +kernel

variable {J : Type}

theorem failed_prefix (G A : Ans → Bool) (f : J → Ans) (l t : List J) (k : ℕ)
    (fail : lost G A f (l ++ t) k = true) : lost G A f l k = true := by
  induction l generalizing k with
  | nil => rfl
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [List.cons_append,lost] at fail
      rw [lost]
      split at fail <;> rename_i h
      · contradiction
      rw [if_neg h]
      split at fail
      · rw [if_pos (by assumption)]
        exact ih _ fail
      · rw [if_neg (by assumption)]
        exact ih _ fail

theorem failed_take (G A : Ans → Bool) (f : J → Ans) (l : List J) (n k : ℕ)
    (fail : lost G A f l k = true) : lost G A f (l.take n) k = true :=
  failed_prefix G A f (l.take n) (l.drop n) k (by rw [List.take_append_drop]; exact fail)

variable [Fintype J] [DecidableEq J] {i : Fin 4} {l : List J}

omit [Fintype J] [DecidableEq J] in
theorem priced_size (len : l.length = offers i.val) :
    (l.take (data i.val).offers).length = (data i.val).offers := by
  rw [List.length_take,len,Nat.min_eq_left (priced_le i)]

theorem priced_failure (c : Fin (newCT i.val)) (f : J → Ans)
    (len : l.length = offers i.val) (unique : l.Nodup)
    (fail : lost (strictHit c) (matchOffer c) f l 14 = true) :
    exhausted (unitPolicy i.val c).step (data i.val).offers 14 ()
      (fun j => f (listSeries _ (priced_size (i := i) len) (unique.take) j)) = true := by
  exact (refusal c f _ (priced_size (i := i) len) unique.take 14).trans
    (failed_take _ _ _ _ _ _ fail)

open Uniform2752.Reuse.Mask (DrawSplit FirstPass)
open ShrincsGolfCandidate.Match (pr pr_equiv pr_fst)
open scoped Classical

def fromSearch (sp : DrawSplit J) (B : (J → Ans) → Prop) (i : Fin 4)
    (c : Fin (newCT i.val)) (short : (sp.N → Ans) → Prop)
    (order : (sp.N → Ans) → List (Fin (2^256)))
    (size : ∀ z, ¬ short z → (order z).length = offers i.val)
    (unique : ∀ z, ¬ short z → (order z).Nodup)
    (small : pr short ≤ (Uniform2753.CountScreen.Rates.loss i.val : ℝ))
    (simulation : ∀ v : J → Ans, ¬ short (sp.equiv v).1 → B v →
      lost (strictHit c) (matchOffer c) (fun j => BitVec.ofFin ((sp.equiv v).2 j))
        (order (sp.equiv v).1) 14 = true) :
    FirstPass i.val J B where
  sp := sp
  short := short
  pairs z ok := listSeries _ (priced_size (i := i) (size z ok)) ((unique z ok).take)
  carry := c
  first v ok bad := priced_failure (i := i) c (fun j => BitVec.ofFin ((sp.equiv v).2 j))
    (size _ ok) (unique _ ok) (simulation v ok bad)
  loss := ((pr_equiv sp.equiv (fun z => short z.1)).trans
    (pr_fst (Ω' := CarryPath.Table (2^256)) short)).le.trans small

end
end Uniform2752.GiveUp.LogRows
