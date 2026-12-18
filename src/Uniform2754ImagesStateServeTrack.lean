import Uniform2754ImagesStateDriveBack
import Uniform2754ImagesStateServe
namespace Uniform2754.Calls.Stream
variable {V A S : Type} (r : V → V → Bool) (next : S → Option (V × S))
variable (G R : A → Bool) (f : V × V → A)
theorem servingTrack {get : ℕ → Option V} {cap : ℕ} (P : Tracks next get cap)
    (n k : ℕ) (d : Cursor V) (y : S) (v : ℕ × Bool) (m : Cursor V) (z : S)
    (p : P.atIndex y d.position) (bound : d.position+d.fuel ≤ cap) (q : serving r next G R f n k d y = some (v,m,z)) :
    P.atIndex z m.position ∧ v.1 ≤ n ∧ m.position + m.fuel = d.position + d.fuel := by
  induction n generalizing k d y v m z with
  | zero => rw [serving] at q;cases q;exact ⟨p,le_rfl,rfl⟩
  | succ n ih =>
    cases k with
    | zero => rw [serving] at q;cases q;exact ⟨p,Nat.zero_le _,rfl⟩
    | succ k =>
      rw [serving] at q
      cases b : drive r next d.fuel d.position 1 d.buffer d.pending y with
      | none => simp [b] at q
      | some w =>
        obtain ⟨⟨xs,c⟩,s⟩ := w
        obtain ⟨r1,r2⟩ := driveBack r next get cap P _ _ _ _ _ _ _ _ p bound b
        have eq : c.position+c.fuel = d.position+d.fuel :=
          (progress r get _ _ _ _ _ _ r1).2.1
        cases xs with
        | nil => simp [b] at q
        | cons x xs =>
          cases xs with
          | cons => simp [b] at q
          | nil =>
            by_cases a : G (f x) = true
            · simp only [b,Option.bind_eq_bind,Option.bind_some,a,if_true,Option.pure_def] at q
              cases q
              exact ⟨r2,Nat.succ_le_succ (Nat.zero_le n),eq⟩
            let j := if R (f x) then k else k+1
            cases e : serving r next G R f n j c s with
            | none => unfold j at e; simp [b,a,e] at q
            | some w =>
              obtain ⟨o,l,i⟩ := w
              obtain ⟨g,le,u⟩ := ih _ _ _ _ _ _ r2 (eq.le.trans bound) e
              unfold j at e
              simp only [b,Option.bind_eq_bind,Option.bind_some,a,if_false,Option.pure_def,e,
                Bool.false_eq_true] at q
              cases q
              exact ⟨g,Nat.succ_le_succ le,u.trans eq⟩
#print axioms servingTrack
end Uniform2754.Calls.Stream
