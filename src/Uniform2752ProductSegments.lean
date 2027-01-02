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

abbrev runStep (a b sh m hi : Nat) :=
  stepK (Int.ofNat (2 ^ a)) (Int.ofNat (2 ^ (16 * a)))
    (Int.ofNat (2 ^ b)) (Int.ofNat (2 ^ (16 * b))) sh m 0 hi

theorem Run.packed {f : StK → Corner → StK} {xs : List (List Corner)}
    {s : StK} {a b : Nat} {v : List StoreK} (off d : Nat)
    (h : Run f (fun i => if i = 0 then s else encS a b (v.getD (off+(i-1)) default))
      0 (d+1) xs) :
    xs.flatten.foldl f s = encS a b (v.getD (off+d) default) :=
  Run.out (fun i => encS a b (v.getD (off+i) default)) d h

#print axioms Run.packed

#print axioms Run.out
#print axioms Run.empty
#print axioms Run.cons
#print axioms Run.join
end Uniform2754.ChainDetailed.Product.RankCert
