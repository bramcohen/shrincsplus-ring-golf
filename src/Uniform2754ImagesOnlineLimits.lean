import Uniform2754ImagesSupplyWalk
import Uniform2754ImagesDrainProgress
namespace Uniform2754.Calls.Stream
variable {V A : Type} (r : V → V → Bool) (get : ℕ → Option V)
variable (G R : A → Bool) (f : V × V → A)
theorem serveLimits (n k : ℕ) (d : Cursor V) (v : ℕ × Bool) (m : Cursor V)
    (e : serve r get G R f n k d = some (v,m)) :
    v.1 ≤ n ∧ m.position + m.fuel = d.position + d.fuel := by
  induction n generalizing k d v m with
  | zero => rw [serve] at e;cases e;exact ⟨le_rfl,rfl⟩
  | succ n ih =>
    cases k with
    | zero => rw [serve] at e;cases e;exact ⟨Nat.zero_le _,rfl⟩
    | succ k =>
      rw [serve] at e
      cases q : resumeCursor r get d 1 with
      | none => simp [q] at e
      | some z =>
        have cap := (progress r get _ _ _ _ _ _ q).2.1
        obtain ⟨l,c⟩ := z
        cases l with
        | nil => simp [q] at e
        | cons x xs =>
          cases xs with
          | cons => simp [q] at e
          | nil =>
            by_cases a : G (f x) = true
            · simp only [q,Option.bind_eq_bind,Option.bind_some,a,if_true,Option.pure_def] at e
              cases e
              exact ⟨Nat.succ_le_succ (Nat.zero_le _),cap⟩
            let j := if R (f x) then k else k+1
            cases s : serve r get G R f n j c with
            | none =>
              unfold j at s
              simp [q,a,s] at e
            | some w =>
              obtain ⟨u,y⟩ := w
              obtain ⟨le,b⟩ := ih _ _ _ _ s
              unfold j at s
              simp only [q,Option.bind_eq_bind,Option.bind_some,a,if_false,Option.pure_def,s,
                Bool.false_eq_true] at e
              cases e
              exact ⟨Nat.succ_le_succ le,b.trans cap⟩
#print axioms serveLimits
end Uniform2754.Calls.Stream
