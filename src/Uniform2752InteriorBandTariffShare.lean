import Uniform2752InteriorBandTariff

/-! Compare the decisions before constructing the coefficients.
See InteriorTariffShare2752.md. -/
namespace Uniform2752InteriorBandTariff
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 800000

def agree (K : Consts) (q r : Nat) : Nat → List Nat → Nat → Nat → Bool
  | 0, _, _, _ => true
  | f+1, ks, left, w =>
    if left = 0 ∨ ks.length = 4 then true
    else if w < 64 then
      choose K q left (ks.foldl max 0) (4-ks.length) ==
        choose K r left (ks.foldl max 0) (4-ks.length)
    else (List.range (1 + min (W w) (4-ks.length))).all fun n =>
      agree K q r f (List.replicate n w ++ ks) (left-n*w) (w/2)

private theorem sameFold {α : Type} (xs : List Nat) (g h : α → Nat → α)
    (e : ∀ n ∈ xs, ∀ a, g a n = h a n) (a : α) : xs.foldl g a = xs.foldl h a := by
  induction xs generalizing a with
  | nil => rfl
  | cons n xs ih =>
    rw [List.foldl_cons,List.foldl_cons,e n List.mem_cons_self]
    exact ih (fun i hi => e i (List.mem_cons_of_mem _ hi)) _

theorem split_agree {K : Consts} {q r f : Nat} {ks : List Nat} {left w : Nat}
    (e : agree K q r f ks left w = true) (T : Terms) :
    split K q f T ks left w = split K r f T ks left w := by
  induction f generalizing ks left w T with
  | zero => rfl
  | succ f ih =>
    rw [agree] at e
    rw [split,split]
    by_cases done : left = 0 ∨ ks.length = 4
    · rw [if_pos done,if_pos done]
    rw [if_neg done] at e
    rw [if_neg done,if_neg done]
    by_cases smallW : w < 64
    · rw [if_pos smallW,beq_iff_eq] at e
      rw [if_pos smallW,if_pos smallW,leaf,leaf,e]
    rw [if_neg smallW,List.all_eq_true] at e
    rw [if_neg smallW,if_neg smallW]
    apply congrArg Prod.fst
    apply sameFold
    intro n hn a
    rw [ih (e n hn)]

def sameDegrees (K : Consts) (q r c : Nat) : Bool := agree K q r 3 [] c 128

theorem tariff_agree {K : Consts} {q r c : Nat} (e : sameDegrees K q r c = true) :
    tariff K q c = tariff K r c := by
  have equal : polynomial K q c = polynomial K r c :=
    congrArg resolve (split_agree (f := 3) (ks := []) (left := c) (w := 128) e [])
  unfold tariff
  rw [equal]

#print axioms split_agree
#print axioms tariff_agree
end Uniform2752InteriorBandTariff
