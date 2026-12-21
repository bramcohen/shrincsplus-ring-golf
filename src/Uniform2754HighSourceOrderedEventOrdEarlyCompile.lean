import Uniform2754HighSourceOrderedEventOrdEarlyReplay

/-! Compile a local natural-valued factor to the same decision tree
used in the replay, following the supplied order of binary and ternary
variables. Only the specified coordinates need to determine the price. -/
namespace Uniform2754.EarlyReplay.Table
open Digit

abbrev Scope := List (Nat × Bool)

def build (f : Env → Nat) : Scope → Env → Table
  | [], v => val (f v)
  | (i,t)::l, v =>
    node i (build f l (setAt v i low)) (build f l (setAt v i mid))
      (if t then build f l (setAt v i high) else val 0)

def admissible (u : Env) (l : Scope) := ∀ i, (i,false) ∈ l → u i ≠ high

theorem build_read (f : Env → Nat) (u v : Env) (l : Scope) (ha : admissible u l)
    (hf : ∀ w, (∀ i t, (i,t) ∈ l → w i = u i) →
      (∀ i, (∀ t, (i,t) ∉ l) → w i = v i) → f w = f u) :
    read u (build f l v) = f u := by
  induction l generalizing v with
  | nil => exact hf v (by simp) (fun _ _ => rfl)
  | cons p l ih =>
    obtain ⟨i,t⟩ := p
    have h := ih (setAt v i (u i)) (fun j hj => ha j (List.mem_cons_of_mem _ hj)) (by
      intro w hw he
      apply hf w
      · intro j s hj
        rcases List.mem_cons.mp hj with h | h
        · cases h
          by_cases h : ∃ b, (i,b) ∈ l
          · obtain ⟨b,hb⟩ := h
            exact hw i b hb
          rw [he i (by simpa using h)]
          simp [setAt]
        exact hw j s h
      · intro j hj
        have hn : i ≠ j := by rintro rfl; exact hj t (List.mem_cons_self ..)
        rw [he j (fun b h => hj b (List.mem_cons_of_mem _ h))]
        simp [setAt,hn])
    rw [build,read]
    cases hu : u i with
    | low => rw [hu] at h; exact h
    | mid => rw [hu] at h; exact h
    | high =>
      cases t with
      | false => exact False.elim (ha i (List.mem_cons_self ..) hu)
      | true => rw [hu] at h; exact h

theorem compile_read (f : Env → Nat) (u v : Env) (l : Scope) (ha : admissible u l)
    (hf : ∀ w, (∀ i t, (i,t) ∈ l → w i = u i) → f w = f u) :
    read u (build f l v) = f u :=
  build_read f u v l ha fun w hw _ => hf w hw

#print axioms compile_read
end Uniform2754.EarlyReplay.Table
