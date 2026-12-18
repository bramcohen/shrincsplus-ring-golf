import Uniform2754ImagesStatePull
import Uniform2754ImagesSupplyWalk
namespace Uniform2754.Calls.Stream
variable {V A S : Type} (r : V → V → Bool) (next : S → Option (V × S))
variable (G R : A → Bool) (f : V × V → A)

def serving : ℕ → ℕ → Cursor V → S → Option ((ℕ × Bool) × Cursor V × S)
  | 0,_,d,y => some ((0,true),d,y)
  | _+1,0,d,y => some ((0,true),d,y)
  | n+1,k+1,d,y => do
    let (([x],c),s) ← drive r next d.fuel d.position 1 d.buffer d.pending y | none
    if G (f x) then return ((1,false),c,s)
    let (out,m,z) ← serving n (if R (f x) then k else k+1) c s
    return ((out.1+1,out.2),m,z)

theorem serving_ok (get : ℕ → Option V) (P : Provides next get)
    (n k : ℕ) (d : Cursor V) (y : S) (v : ℕ × Bool) (m : Cursor V)
    (h : P.atIndex y d.position) (q : serve r get G R f n k d = some (v,m)) :
    ∃ z, serving r next G R f n k d y = some (v,m,z) ∧ P.atIndex z m.position := by
  induction n generalizing k d y v m with
  | zero => rw [serve] at q;cases q;exact ⟨_,rfl,h⟩
  | succ n ih =>
    cases k with
    | zero => rw [serve] at q;cases q;exact ⟨_,rfl,h⟩
    | succ k =>
      rw [serve] at q
      cases b : resumeCursor r get d 1 with
      | none => simp [b] at q
      | some t =>
        obtain ⟨s,l,p⟩ := drive_ok r next get P d.fuel d.position 1 d.buffer d.pending y t h b
        obtain ⟨xs,c⟩ := t
        cases xs with
        | nil => simp [b] at q
        | cons x xs =>
          cases xs with
          | cons => simp [b] at q
          | nil =>
            by_cases a : G (f x) = true
            · simp only [b,Option.bind_eq_bind,Option.bind_some,a,if_true,Option.pure_def] at q
              cases q
              exact ⟨s,by simp [serving,l,a],p⟩
            let j := if R (f x) then k else k+1
            cases e : serve r get G R f n j c with
            | none => unfold j at e; simp [b,a,e] at q
            | some w =>
              obtain ⟨o,t⟩ := w
              obtain ⟨z,g,i⟩ := ih _ _ _ _ _ p e
              unfold j at e g
              simp only [b,Option.bind_eq_bind,Option.bind_some,a,if_false,Option.pure_def,e,
                Bool.false_eq_true] at q
              cases q
              exact ⟨z,by simp [serving,l,a,g],i⟩
#print axioms serving_ok
end Uniform2754.Calls.Stream
