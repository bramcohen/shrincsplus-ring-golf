import Uniform2752NonceAtom
import ReaderPMQuarter2752

/-! Average over two fresh physical nonce entries. See NonceRun2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
set_option exponentiation.threshold 5000

open Uniform2752.Reader.PM (Nonces)
open Short2755.Primary.RootGame.FitsCert (P)

abbrev Tuple (p : P) := Nonces p → Word
abbrev ArrayOf (J : Type) := J → Word
variable {J : Type} [DecidableEq J] (i j : J)

def put (v : ArrayOf J) (a b : Word) : ArrayOf J :=
  fun k => if k = i then a else if k = j then b else v k

theorem putLeft (v : ArrayOf J) (a b : Word) : put i j v a b i = a := if_pos rfl
theorem putRight (ne : i ≠ j) (v : ArrayOf J) (a b : Word) : put i j v a b j = b := by
  simp [put,ne.symm]
theorem putOff (v : ArrayOf J) (a b : Word) {k : J} (hi : k ≠ i) (hj : k ≠ j) :
    put i j v a b k = v k := by simp [put,hi,hj]

abbrev Space (J : Type) := ArrayOf J × Word × Word

def switch (s : Space J) : Space J := (put i j s.1 s.2.1 s.2.2,s.1 i,s.1 j)

theorem twice (ne : i ≠ j) : Function.Involutive (switch i j) := by
  rintro ⟨v,a,b⟩
  change (put i j (put i j v a b) (v i) (v j),put i j v a b i,put i j v a b j) = (v,a,b)
  rw [putLeft,putRight i j ne]
  refine Prod.ext ?_ rfl
  funext k
  by_cases h : k = i
  · subst k; exact putLeft _ _ _ _ _
  by_cases e : k = j
  · subst k; exact putRight _ _ ne _ _ _
  · simp [put,h,e]

def cost (E : Prop) : ℝ := if E then 1 else 0

theorem countCost {X : Type} [Fintype X] (E : X → Prop) :
    (∑ x, cost (E x)) = ((univ.filter E).card : ℝ) := by
  simp [cost,sum_boole]

variable [Fintype J]

theorem fresh (ne : i ≠ j) (E : ArrayOf J → Prop) (price : ℝ)
    (each : ∀ v, (∑ a : Word, ∑ b : Word, cost (E (put i j v a b))) ≤
      Fintype.card Word * (Fintype.card Word * price)) :
    ((univ.filter E).card : ℝ) ≤ Fintype.card (ArrayOf J) * price := by
  let e : Equiv.Perm (Space J) := ⟨switch i j,switch i j,twice i j ne,twice i j ne⟩
  have swap : (∑ s : Space J, cost (E s.1)) =
      ∑ s : Space J, cost (E (put i j s.1 s.2.1 s.2.2)) :=
    Fintype.sum_equiv e.symm _ _ (fun s => by
      change cost (E s.1) = cost (E (switch i j (switch i j s)).1)
      rw [twice i j ne s])
  simp only [Space,Fintype.sum_prod_type] at swap
  have h := swap.le.trans (sum_le_sum (s := univ) (fun v _ => each v))
  simp only [sum_const,card_univ,nsmul_eq_mul,← mul_sum,countCost] at h
  have pos : (0 : ℝ) < Fintype.card Word := by norm_num [Word,Fintype.card_bitVec]
  apply (mul_le_mul_iff_right₀ pos).mp
  apply (mul_le_mul_iff_right₀ pos).mp
  exact h.trans (le_of_eq (by ring))

theorem noncePrice (ne : i ≠ j) (E : ArrayOf J → Prop)
    (impliesEq : ∀ v, E v → project (v i) = project (v j)) :
    ((univ.filter E).card : ℝ) ≤ Fintype.card (ArrayOf J) * (63/64 * fee) := by
  apply fresh i j ne
  intro v
  rw [← card_univ (α := Word),← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun a _ => ?_
  rw [countCost (fun b => E (put i j v a b)),card_univ]
  have sub : (univ.filter (fun b => E (put i j v a b))) ⊆
      univ.filter (fun b => project b ∈ ({project a} : Finset Alphabet)) := by
    intro b h
    have eq := impliesEq _ (mem_filter.mp h).2
    rw [putLeft,putRight i j ne] at eq
    exact mem_filter.mpr ⟨mem_univ _,mem_singleton.mpr eq.symm⟩
  refine (Nat.cast_le.mpr (card_le_card sub)).trans ((wordMass _).trans ?_)
  simpa using mul_le_mul_of_nonneg_left atomBounds.1 (Nat.cast_nonneg (α := ℝ) (Fintype.card Word))

#print axioms putLeft
#print axioms putRight
#print axioms putOff
#print axioms twice
#print axioms countCost
#print axioms fresh
#print axioms noncePrice
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
