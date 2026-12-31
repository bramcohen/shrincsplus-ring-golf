import Uniform2752InteriorJointAtomProduct
import Uniform2752InteriorJointMaskSound

/-! JointBlockProduct2752. -/
namespace Uniform2752InteriorBandCore.Exact
set_option autoImplicit false
def extend (M : MaskIn) (T : Nat → List Atom) (a : List Atom) (j : Nat) :=
  if M.support.testBit j then a ++ T (j+1) else a

def alternatives (M : MaskIn) (T : Nat → List Atom) :=
  (List.range 4).foldl (extend M T) []

def block (M : MaskIn) (T : Nat → List Atom) (w c m : Nat) :=
  cross (cross (cross [(15,0,w)] (copies (T M.force) (forced M)))
    (copies (T 0) c)) (copies (alternatives M T) m)

private theorem altEval (K : Consts) (M : MaskIn) (T : Nat → List Atom)
    (v : Profile) (i : Nat)
    (h : ∀ r, r ≤ 4 → evalAt (2^stride K M) i (T r) = factor K M v r) :
    evalAt (2^stride K M) i (alternatives M T) = arrival K M v := by
  let E := evalAt (2^stride K M) i
  have e (l : List Nat) (hl : ∀ j ∈ l, j < 4) (a : List Atom) :
      E (l.foldl (extend M T) a) =
        l.foldl (fun s j => if M.support.testBit j then s + factor K M v (j+1) else s) (E a) := by
    induction l generalizing a with
    | nil => rfl
    | cons j l ih =>
      rw [List.foldl_cons, List.foldl_cons, ih (fun k hk => hl k (by simp [hk]))]
      have add : E (a ++ T (j+1)) = E a + E (T (j+1)) := by simp [E,evalAt,mass,emit]
      unfold extend
      split
      · rw [add, show E (T (j+1)) = _ from h (j+1) (hl j (by simp))]
      · rfl
  exact e _ (fun _ hj => List.mem_range.mp hj) []

private theorem altWeight (M : MaskIn) (T : Nat → List Atom)
    (h : ∀ r, r ≤ 4 → weight (T r) ≤ 16*M.n) :
    weight (alternatives M T) ≤ 4*(16*M.n) := by
  have e (l : List Nat) (hl : ∀ j ∈ l, j < 4) (a : List Atom) :
      weight (l.foldl (extend M T) a) ≤ weight a + l.length*(16*M.n) := by
    induction l generalizing a with
    | nil => simp
    | cons j l ih =>
      rw [List.foldl_cons,List.length_cons,Nat.succ_mul]
      refine Nat.le_trans (ih (fun k hk => hl k (by simp [hk])) _) ?_
      have add : weight (a ++ T (j+1)) = weight a + weight (T (j+1)) := by simp [weight]
      have hm := h (j+1) (hl j (by simp))
      unfold extend
      split <;> omega
  simpa [alternatives,weight] using e (List.range 4) (fun _ hj => List.mem_range.mp hj) []
theorem blockEval (K : Consts) (M : MaskIn) (T : Nat → List Atom)
    (v : Profile) (i w c m : Nat) (hi : i < 16) (hw : v.2 = w)
    (h : ∀ r, r ≤ 4 ∨ r = M.force → evalAt (2^stride K M) i (T r) = factor K M v r) :
    evalAt (2^stride K M) i (block M T w c m) =
      seed K M v * factor K M v 0 ^ c * arrival K M v ^ m := by
  have full : hit 15 0 i = 1 := (by decide : ∀ j : Fin 16, hit 15 0 j.val = 1) ⟨i,hi⟩
  have one : evalAt (2^stride K M) i [(15,0,w)] = w := by
    change hit 15 0 i * (w * (2^stride K M)^0) + 0 = _
    simp [full]
  simp only [block,crossEval,copiesEval _ _ _ _ hi,one,
    h M.force (.inr rfl), h 0 (.inl (by decide)), altEval K M T v i (fun r hr => h r (.inl hr)),
    seed,hw,forced]
  split <;> simp

theorem blockWeight (M : MaskIn) (T : Nat → List Atom) (w c m : Nat)
    (h : ∀ r, r ≤ 4 ∨ r = M.force → weight (T r) ≤ 16*M.n) :
    weight (block M T w c m) ≤ w * (16*M.n)^(c+m+forced M) * 4^m := by
  have one : weight [(15,0,w)] = w := by simp [weight]
  simp only [block,crossWeight,copiesWeight,one]
  refine Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul_left w (Nat.pow_le_pow_left (h _ (.inr rfl)) (forced M)))
    (Nat.pow_le_pow_left (h 0 (.inl (by decide))) c))
    (Nat.pow_le_pow_left (altWeight M T (fun r hr => h r (.inl hr))) m)) ?_
  apply Nat.le_of_eq
  rw [Nat.mul_pow 4 (16*M.n) m, Nat.pow_add, Nat.pow_add]
  ac_rfl
#print axioms blockWeight
#print axioms blockEval
end Uniform2752InteriorBandCore.Exact
