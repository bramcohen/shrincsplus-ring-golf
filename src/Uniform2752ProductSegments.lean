import Uniform2752FinalPProductRankCertKGroups

namespace Uniform2754.ChainDetailed.Product.RankCert
set_option autoImplicit false

def Run {α β : Type} (f : α → β → α) (T : Nat → α)
    (i j : Nat) (xs : List (List β)) : Prop :=
  xs.flatten.foldl f (T i) = T j

theorem Run.empty {α β : Type} {f : α → β → α} {T : Nat → α} (i : Nat) :
    Run f T i i [] := rfl

theorem Run.cons {α β : Type} {f : α → β → α} {T : Nat → α}
    {i j : Nat} {x : List β} {xs : List (List β)}
    (h : x.foldl f (T i) = T (i+1)) (tail : Run f T (i+1) j xs) :
    Run f T i j (x :: xs) := by
  unfold Run
  rw [List.flatten_cons, List.foldl_append, h]
  exact tail

theorem Run.join {α β : Type} {f : α → β → α} {T : Nat → α}
    {i j k : Nat} {xs ys : List (List β)}
    (a : Run f T i j xs) (b : Run f T j k ys) :
    Run f T i k (xs ++ ys) := by
  unfold Run at *
  rw [List.flatten_append, List.foldl_append, a, b]

theorem Run.out {α β : Type} {f : α → β → α}
    {xs : List (List β)} {s : α} (read : Nat → α) (d : Nat)
    (h : Run f (fun i => if i = 0 then s else read (i-1)) 0 (d+1) xs) :
    xs.flatten.foldl f s = read d := by
  exact h

abbrev sK (b1 b2 : Nat) := stepK (Int.ofNat (2 ^ b1)) (Int.ofNat (2 ^ (16 * b1))) (Int.ofNat (2 ^ b2)) (Int.ofNat (2 ^ (16 * b2)))
end Uniform2754.ChainDetailed.Product.RankCert
