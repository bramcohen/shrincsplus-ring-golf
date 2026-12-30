import SourceAgeBlock2752

/-! SourceOldAge2752.md. -/
namespace RetainPacked2752.AgeRows
set_option autoImplicit false
set_option maxHeartbeats 1000000
private theorem add_scale (n c : Nat) (f : Nat → Nat) :
    add (fun j => c * f j) n = c * add f n := by
  induction n with
  | zero => rw [add,add,Nat.mul_zero]
  | succ n ih => rw [add,add,ih,Nat.mul_add]

private theorem add_same (n : Nat) (f g : Nat → Nat) (h : ∀ i < n, f i = g i) :
    add f n = add g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [add,add,ih (fun i hi => h i (by omega)),h n (by omega)]

theorem literal_eq (d B v F E : Nat) (w : Nat → Mass) :
    add (fun z => F^(d-z) * explicitAge B v E (w z) z) (d+1) = literal B v F E w d := by
  induction d with
  | zero => simp [add,literal]
  | succ d ih =>
    rw [literal,← ih,← add_scale,add,Nat.sub_self,Nat.pow_zero,Nat.one_mul]
    refine congrArg (· + _) (add_same _ _ _ ?_)
    intro i hi
    rw [show d+1-i = (d-i)+1 by omega,Nat.pow_succ',Nat.mul_assoc]

theorem blockTags_sum (w : State) (u b q E H : Nat) (weights : Nat → Mass) :
    add (blockTags w u b q E H weights) (q-w.k-w.x-w.y+1) =
      secondPart w u b E H *
        (oldest (1+2*(den u b/4096)*(E+H)) (2*(den u b/4096))
          (1+num u b*(E+H)) weights (q-w.k-w.x-w.y)).read E := by
  rw [read_oldest,← literal_eq,← add_scale]
  refine add_same _ _ _ ?_
  intro i _
  rw [blockTags_eq, Nat.mul_assoc (secondPart ..)]

#print axioms add_scale
#print axioms add_same
#print axioms literal_eq
#print axioms blockTags_sum
end RetainPacked2752.AgeRows
