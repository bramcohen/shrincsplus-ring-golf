import Uniform2754LatePrefixRankPrice

/-! The exact product of rank prices for one trace across the eleven independent blocks. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.RankMask
open Finset Contacts Paths
open scoped Classical
noncomputable section

theorem mean_product {B : Type} [Fintype B] [DecidableEq B] {A : B → Type}
    [∀ b, Fintype (A b)] (f : ∀ b, A b → ℚ) :
    avg (fun y : ∀ b, A b => ∏ b, f b (y b)) = ∏ b, avg (f b) := by
  unfold avg
  rw [prod_div_distrib, Fintype.prod_sum, Fintype.card_pi, Nat.cast_prod]

variable {I : Type} [Fintype I] [DecidableEq I]

def columns : (I → Vector11) ≃ ((b : Fin 11) → I → Fin (radix b.val)) where
  toFun y b i := y i b
  invFun u i b := u b i
  left_inv _ := rfl
  right_inv _ := rfl

theorem mean_columns (f : ∀ b : Fin 11, (I → Fin (radix b.val)) → ℚ) :
    avg (fun y : I → Vector11 => ∏ b, f b (fun i => y i b)) =
      ∏ b, avg (f b) := by
  rw [←mean_product]
  let e := columns (I:=I)
  unfold avg
  rw [Fintype.card_congr e, ←Equiv.sum_comp e]
  rfl

variable (m : Fin 11 → I → Finset (Fin 4)) (R E : Fin 11 → Finset (Fin 4))

def stripEvent (z : Vector11) (y : I → Vector11) :=
  ∀ b : Fin 11, accepts (covered (digitTest b.val) (m b) (z b) (fun i => y i b)) (R b) (E b)

theorem strip_at_target (z : Vector11) :
    probability (stripEvent m R E z) =
      ∏ b : Fin 11, probability (fun y : I → Fin (radix b.val) =>
        accepts (covered (digitTest b.val) (m b) (z b) y) (R b) (E b)) := by
  let f (b : Fin 11) (y : I → Fin (radix b.val)) :=
    Masks.ind (accepts (covered (digitTest b.val) (m b) (z b) y) (R b) (E b))
  change avg _ = ∏ b, avg (f b)
  rw [←mean_columns]
  congr 1
  funext y
  simp only [f, Masks.ind, stripEvent, prod_boole, mem_univ, true_implies]
  split_ifs with h <;> simp [h]

theorem stripPrice :
    avg (fun z => probability (stripEvent m R E z)) =
      ∏ b : Fin 11, price (digitTest b.val) (m b) (R b) (E b) := by
  simp_rw [strip_at_target, price_eq]
  exact mean_product (A:=fun b : Fin 11 => Fin (radix b.val))
    (fun b w => probability (fun y => accepts (covered (digitTest b.val) (m b) w y) (R b) (E b)))

#print axioms stripPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.RankMask
