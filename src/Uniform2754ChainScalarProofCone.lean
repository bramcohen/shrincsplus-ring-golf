import Uniform2754ChainScalarProofDiff
namespace Uniform2754.ChainScalarProof
open Short2755.Primary.RootGame.Alias29.Reentry.Partial Finset
open _root_.Alias29
set_option maxHeartbeats 5000000
set_option maxRecDepth 22000
noncomputable section

open Short2755.Primary.RootGame.Alias29.Contacts
abbrev M := Masks.Mask
abbrev Sub := Finset (Fin 4)
def cond (S : Sub) (m : M) : Prop := ∀ i, m i=true → i ∈ S
open scoped Classical
def atomMass (S : Sub) (n : ℕ) (m : M) : ℕ := if cond S m then n else 0

inductive Cone : (M → ℕ) → Prop where
  | atom (S : Sub) (n : ℕ) : Cone (atomMass S n)
  | add {f g} : Cone f → Cone g → Cone (fun m => f m+g m)

theorem Cone.const (n : ℕ) : Cone (fun _ => n) := by
  rw [show (fun _ : M => n) = atomMass univ n by funext m; simp [atomMass,cond]]
  exact Cone.atom ..

theorem Cone.mul {f g} (a : Cone f) (b : Cone g) : Cone (fun m => f m*g m) := by
  induction a with
  | add _ _ h k => simpa only [add_mul] using Cone.add h k
  | atom S n =>
    induction b with
    | add _ _ h k => simpa only [mul_add] using Cone.add h k
    | atom T l =>
      have e : (fun m => atomMass S n m * atomMass T l m) = atomMass (S ∩ T) (n*l) := by
        funext m
        have q : cond (S ∩ T) m ↔ cond S m ∧ cond T m := by
          simp [cond,forall_and]
        simp only [atomMass,q]
        split_ifs <;> simp_all
      rw [e]
      exact Cone.atom .. 

theorem Cone.pow {f} (a : Cone f) (n : ℕ) : Cone (fun m => f m ^ n) := by
  induction n with
  | zero => simpa using Cone.const 1
  | succ n ih => simpa only [pow_succ] using ih.mul a

theorem Cone.sum {α : Type} [DecidableEq α] (s : Finset α) (f : α → M → ℕ) (a : ∀ i ∈ s, Cone (f i)) :
    Cone (fun m => ∑ i ∈ s, f i m) := by
  induction s using Finset.induction_on with
  | empty => simpa using Cone.const 0
  | @insert i s hi ih =>
    simp_rw [sum_insert hi]
    exact Cone.add (a _ (mem_insert_self ..)) (ih fun j hj => a _ (mem_insert_of_mem hj))
#print axioms Cone.mul
end
end Uniform2754.ChainScalarProof
