import Uniform2752JoinCursor

/-! The matching suffix at a saved cursor. The start k counts physical
partners already compared, including those with unequal labels. -/

namespace Uniform2752.JoinPartner
open Uniform2752.JoinReuse Uniform2752.JoinCursor
set_option autoImplicit false

def entry (s k : ℕ) : Pair := if s%2 = 0 then (s/2,k) else (k,s/2)

def pending (test : Pair → Bool) (s k n : ℕ) :=
  ((List.range' k n).map (entry s)).filter test

def width (nx ny s : ℕ) :=
  if s%2 = 0 then
    if s/2 < nx then min (s/2) ny else 0
  else if s/2 < ny then min (s/2+1) nx else 0

variable {test : Pair → Bool} {s nx ny cap k n i : ℕ} {out : List Pair}

theorem initial : pending test s 0 (width nx ny s) = step test nx ny s := by
  unfold pending width step entry
  split <;> split <;> simp [List.range_eq_range']

theorem begin_row (h : Inv test nx ny cap s out []) (more : s < nx+ny) :
    Inv test nx ny cap (s+1) out (pending test s 0 (width nx ny s)) := by
  rw [initial]
  exact draw h more

theorem empty (skip : ∀ j < n, test (entry s (k+j)) ≠ true) :
    pending test s k n = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro p hp
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
  obtain ⟨j,hj,rfl⟩ := List.mem_range'.mp hx
  simpa only [Nat.one_mul] using skip j hj

theorem advance (h : Inv test nx ny cap (s+1) out (pending test s k n))
    (skip : ∀ j < n, test (entry s (k+j)) ≠ true) :
    Inv test nx ny cap (s+1) out [] := by
  rwa [empty skip] at h

theorem next_hit (hi : i < n) (skip : ∀ j < i, test (entry s (k+j)) ≠ true)
    (hit : test (entry s (k+i)) = true) :
    pending test s k n =
      entry s (k+i) :: pending test s (k+i+1) (n-(i+1)) := by
  have e : List.range' k n =
      List.range' k i ++ (k+i) :: List.range' (k+i+1) (n-(i+1)) := by
    rw [← List.range'_succ, List.range'_append_1]
    congr 1
    omega
  have no := empty skip
  unfold pending at no ⊢
  rw [e,List.map_append,List.filter_append,no,List.nil_append,List.map_cons]
  simp [hit]

theorem save (h : Inv test nx ny cap (s+1) out (pending test s k n))
    (room : out.length < cap) (hi : i < n)
    (skip : ∀ j < i, test (entry s (k+j)) ≠ true) (hit : test (entry s (k+i)) = true) :
    Inv test nx ny cap (s+1) (out ++ [entry s (k+i)])
      (pending test s (k+i+1) (n-(i+1))) := by
  rw [next_hit hi skip hit] at h
  exact emit h room

#print axioms begin_row
#print axioms advance
#print axioms save
end Uniform2752.JoinPartner
