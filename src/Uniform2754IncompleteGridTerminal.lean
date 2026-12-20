import Uniform2754IncompleteGridValue
namespace Uniform2754.GridCalc
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open IncompleteRows (Roots lowerNode upperNode)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 9000

open Terminal

theorem mark_pos (r a i : ℕ) : 0 < (mark r a i).2 :=
  Nat.mul_pos (by decide : 0 < 1) (root_pos _ _ _)

theorem mark_eq {r a i : ℕ} (hr : 0 < r) (ok : valid r 1 (denom r a i) = true) :
    marked grid a r i = (amount (mark r a i) : ℚ) := by
  have eq := root_eq r 1 (denom r a i) hr (by unfold denom; positivity) ok
  unfold mark marked lagPrice
  rw [amount_mul,←eq]
  simp only [amount,denom,Nat.cast_mul,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,div_one,
    pow_add,pow_mul,one_div,mul_inv,inv_pow,NNRat.cast_mul,NNRat.cast_pow,NNRat.cast_ofNat]

theorem node_eq {a e i : ℕ} (ok : valid 8 (nodeBase a i) (nodeDiv a e i) = true) :
    (IncompleteRows.price grid a e i).2 = amount (node a e i) := by
  have eq := root_eq 8 (nodeBase a i) (nodeDiv a e i) (by decide) (by unfold nodeDiv; positivity) ok
  unfold node
  rw [←eq]
  simp only [IncompleteRows.price,nodeBase,nodeDiv,Nat.cast_pow,Nat.cast_ofNat]

theorem terminal_ok {r a i : ℕ} (hr : 0 < r) (ok : terminal r a i = true) :
    slotChord grid a r i ∧ (i < 9 → marked grid a r (i+1) ≤ marked grid a r i) := by
  simp only [terminal,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨m,l⟩,u⟩,c⟩,later⟩ := ok
  constructor
  · unfold slotChord
    dsimp only
    rw [mark_eq hr m,node_eq (e:=lowerNode r) l,node_eq (e:=upperNode r) u]
    have h := amount_chord r (p:=mark r a i) (x:=node a (low r) i) (y:=node a (high r) i)
      (mark_pos _ _ _) (root_pos _ _ _) (root_pos _ _ _) c
    exact_mod_cast h
  intro hi
  rw [if_pos hi,Bool.and_eq_true] at later
  rw [mark_eq hr later.1,mark_eq hr m]
  exact_mod_cast amount_le (mark_pos _ _ _) (mark_pos _ _ _) later.2

#print axioms terminal_ok
end
end Uniform2754.GridCalc
