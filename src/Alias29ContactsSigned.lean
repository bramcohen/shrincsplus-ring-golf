import Alias29ContactsQuiet
namespace Short2755.Primary.RootGame.Alias29.FastPairs
open PhysicalRanks Finset Contacts Contacts.Masks
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 500000

def shapeEquiv : (Bool × Bool × Bool × Bool) ≃ Mask where
  toFun p := shape p.1 p.2.1 p.2.2.1 p.2.2.2
  invFun m := (m 0,m 1,m 2,m 3)
  left_inv p := rfl
  right_inv m := by funext i; fin_cases i <;> rfl

theorem signs (s t l r : Bool) : (sign4 s t l r : ℚ) = Masks.sign (shape s t l r) := by
  simp [Masks.sign,Fin.prod_univ_succ,sign4,shape,parity,Masks.pick]

theorem unpackMasks (f : Mask → ℚ) : (∑ m, f m) =
    ∑ s : Bool, ∑ t : Bool, ∑ l : Bool, ∑ r : Bool, f (shape s t l r) := by
  rewrite [←Equiv.sum_comp shapeEquiv f]
  simp_rw [Fintype.sum_prod_type]
  rfl

theorem evalPrefix (f : Nat → Nat → Int) (n : Nat) : evaluate f n =
    ∑ i ∈ range n, (multiplicity i : Int) * formula f (cell (aa i) (bb i) (cc i)) := by
  induction n with
  | zero => simp [evaluate]
  | succ n ih => rw [evaluate,ih,sum_range_succ,add_comm]

theorem evalAll (f : Nat → Nat → Int) : evaluate f 165 =
    ∑ r : Rank, complete (measures r.1) f := by
  rewrite [evalPrefix,←Fin.sum_univ_eq_sum_range,Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  dsimp only
  rw [multiplicityEq,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      assess (measures i) f (by simp [measures,cell])]
  rfl

theorem swapColumn (F : Column → ℚ) : (∑ i, F i) =
    ∑ r : Rank, ∑ u : Bool, ∑ v : Bool, F (u,v,r) := by
  simp_rw [Fintype.sum_prod_type]
  rewrite [sum_comm (s:=(univ : Finset Rank))]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]

theorem signedCount (f : Nat → Nat → Int) : (evaluate f 165 : ℚ) =
    ∑ i : Column, ∑ m : Mask, Masks.sign m * (f (centerAt i m 0) (offAt i m) : ℚ) := by
  rewrite [evalAll,swapColumn]
  unfold complete
  push_cast
  refine sum_congr rfl fun r _ => sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  rewrite [unpackMasks]
  simp_rw [signs]
  rfl

#print axioms signedCount
end
end Short2755.Primary.RootGame.Alias29.FastPairs
