import Uniform2752JoinReuse

/-! Lazy steps are computed before the children are complete. The saved
partner suffix and the number of completed draws determine the same
prefix as the completed enumeration. -/

namespace Uniform2752.JoinCursor
open Uniform2752.JoinReuse
set_option autoImplicit false

variable {test localTest : Pair → Bool} {nx ny cap s : ℕ}

/-- Only the just-delivered index and its older partners are needed. -/
theorem step_eq {x y : ℕ}
    (hx : (s+2)/2 ≤ x) (hy : (s+1)/2 ≤ y) (lx : x ≤ nx) (ly : y ≤ ny)
    (same : ∀ p : Pair, p.1 < x → p.2 < y → localTest p = test p) :
    step localTest x y s = step test nx ny s := by
  unfold step
  split
  · rw [if_pos (by omega), if_pos (by omega),
      show min (s/2) y = s/2 by omega, show min (s/2) ny = s/2 by omega]
    apply List.filter_congr
    intro p h
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
    have := List.mem_range.mp hk
    apply same <;> simp only <;> omega
  · rw [if_pos (by omega), if_pos (by omega),
      show min (s/2+1) x = s/2+1 by omega, show min (s/2+1) nx = s/2+1 by omega]
    apply List.filter_congr
    intro p h
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
    have := List.mem_range.mp hk
    apply same <;> simp only <;> omega

def stream (test : Pair → Bool) (nx ny s : ℕ) :=
  (List.range s).flatMap (step test nx ny)

theorem next : stream test nx ny (s+1) = stream test nx ny s ++ step test nx ny s := by
  simp [stream, List.range_succ, List.flatMap_append]

structure Inv (test : Pair → Bool) (nx ny cap s : ℕ) (out q : List Pair) : Prop where
  limit : s ≤ nx+ny
  fits : out.length ≤ cap
  seen : out ++ q = stream test nx ny s

variable {out q : List Pair}

theorem start : Inv test nx ny cap 0 [] [] := ⟨Nat.zero_le _,Nat.zero_le _,rfl⟩

theorem draw (h : Inv test nx ny cap s out []) (more : s < nx+ny) :
    Inv test nx ny cap (s+1) out (step test nx ny s) := by
  have e := h.seen
  rw [List.append_nil] at e
  exact ⟨more,h.fits,by rw [next,e]⟩

theorem lazy_draw (h : Inv test nx ny cap s out []) {x y : ℕ}
    (hx : (s+2)/2 ≤ x) (hy : (s+1)/2 ≤ y) (lx : x ≤ nx) (ly : y ≤ ny)
    (same : ∀ p : Pair, p.1 < x → p.2 < y → localTest p = test p) :
    Inv test nx ny cap (s+1) out (step localTest x y s) := by
  rw [step_eq hx hy lx ly same]
  exact draw h (by omega)

theorem emit {p : Pair} (h : Inv test nx ny cap s out (p::q)) (room : out.length < cap) :
    Inv test nx ny cap s (out ++ [p]) q :=
  ⟨h.limit,by simp; omega,by simpa using h.seen⟩

theorem resume (h : Inv test nx ny cap s out q) :
    out = (first test nx ny cap).take out.length := by
  have more (m : ℕ) (le : s ≤ m) : ∃ tail, stream test nx ny m = out ++ tail := by
    induction le with
    | refl => exact ⟨q,h.seen.symm⟩
    | @step k _ ih =>
      obtain ⟨tail,e⟩ := ih
      exact ⟨tail ++ step test nx ny k,by rw [next,e,List.append_assoc]⟩
  obtain ⟨tail,e⟩ := more _ h.limit
  change out = ((stream test nx ny (nx+ny)).take cap).take out.length
  rw [e,List.take_take,Nat.min_eq_left h.fits,List.take_left]

theorem finish (h : Inv test nx ny cap s out q)
    (stop : out.length = cap ∨ (s = nx+ny ∧ q = [])) :
    out = first test nx ny cap := by
  rcases stop with full | ⟨rfl,rfl⟩
  · have e := resume h
    rwa [List.take_of_length_le (full.symm ▸ List.length_take_le _ _)] at e
  · have e := h.seen
    rw [List.append_nil] at e
    change out = (stream test nx ny (nx+ny)).take cap
    rw [← e,List.take_of_length_le h.fits]

#print axioms lazy_draw
#print axioms emit
#print axioms resume
#print axioms finish
end Uniform2752.JoinCursor
