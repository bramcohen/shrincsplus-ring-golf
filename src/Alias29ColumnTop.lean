import Alias29ColumnOrbit
namespace Short2755.Primary.RootGame.Alias29.Column.Top
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 12000
set_option exponentiation.threshold 10000
abbrev Right := Fin Alt131.radix
variable {J : Type} [DecidableEq J]

/-- Condition on all lower answers and the full right tables. Lists are in the
order the corresponding lower searches present their pairs. Indices are input
addresses, so repeated inputs use the same random label. -/
structure Side (J : Type) where
  warm : List J
  forced : ℕ → List J
  candidates : ℕ → List J

structure Plan (J : Type) where
  left : Side J
  right : Side Right
  fuel : ℕ

def add (old more : List J) := more.foldl (fun m j => if j ∈ m then m else m ++ [j]) old

theorem add_mem (old more : List J) (x : J) :
    x ∈ add old more ↔ x ∈ old ∨ x ∈ more := by
  induction more generalizing old with
  | nil => simp [add]
  | cons i l ih =>
    change x ∈ add (if i ∈ old then old else old ++ [i]) l ↔ _
    rw [ih]
    by_cases e : i ∈ old
    · simp only [if_pos e,List.mem_cons]
      aesop
    · simp only [if_neg e,List.mem_cons,List.mem_append,List.mem_singleton]
      tauto

def complete (side : Side J) (seen : List J) :=
  add seen (side.forced seen.length ++ side.candidates seen.length)

theorem lookup_exists (side : Side J) (seen : List J) {j : J}
    (h : j ∈ side.candidates seen.length) : j ∈ complete side seen := by
  rw [complete,add_mem]
  exact .inr (List.mem_append_right _ h)

def batch (side : Side J) (eq : J → J → Bool) (seen : List J) :=
  let m := complete side seen
  (side.candidates seen.length).filter fun i => (m.filter (eq i)).length == 1

def agree (v : View J) (p : J × Right) : Bool := decide ((v.low p.1).val = p.2.val % 524288)
def first (v : View J) (xs : List J) (ys : List Right) :=
  (xs.flatMap fun i => ys.map fun y => (i,y)).find? (agree v)

inductive Stop (J : Type)
  | found (i : J) (y : Right)
  | fallback (xs : List J) (ys : List Right)

/-- A twin is included in the fallback memory but never offered as a lazy match. -/
def fill (v : View J) : ℕ → List J → List Right → List J → List Right → Stop J
  | 0,_,_,xs,ys => .fallback xs ys
  | n+1,l,r,xs,ys =>
    if xs.length = ys.length then
      match l with
      | [] => .fallback xs ys
      | i::is =>
        if xs.any (v.equal i) then .fallback (xs ++ [i]) ys
        else match first v [i] ys with
          | some (j,y) => .found j y
          | none => fill v n is r (xs ++ [i]) ys
    else
      match r with
      | [] => .fallback xs ys
      | y::rs =>
        if y ∈ ys then .fallback xs (ys ++ [y])
        else match first v xs [y] with
          | some (i,z) => .found i z
          | none => fill v n l rs xs (ys ++ [y])

theorem first_ok {v : View J} {xs : List J} {ys : List Right} {i y}
    (e : first v xs ys = some (i,y)) : (v.low i).val = y.val % 524288 :=
  of_decide_eq_true (List.find?_some e : agree v (i,y) = true)

theorem fill_ok {v : View J} {n : ℕ} {xs l : List J} {ys r : List Right} {i y}
    (e : fill v n l r xs ys = .found i y) : (v.low i).val = y.val % 524288 := by
  induction n generalizing l r xs ys with
  | zero => simp [fill] at e
  | succ n ih =>
    rw [fill.eq_def] at e
    split at e
    · contradiction
    rename_i a b c d m i1 i2 i3 i4 eq
    have em : n = i4 := Nat.succ.inj eq
    subst i4
    split at e <;> split at e <;> try contradiction
    all_goals
      split at e
      · contradiction
      split at e
      · cases e
        exact first_ok (by assumption)
      · exact ih e

def choose (p : Plan J) (v : View J) :=
  match fill v p.fuel p.left.warm p.right.warm [] [] with
  | .found i y => some (i,y)
  | .fallback xs ys =>
    first v (batch p.left v.equal xs) (batch p.right (· == ·) ys)

def policy (p : Plan J) : Policy J where
  choose := choose p
  matched := by
    intro v i y e
    unfold choose at e
    split at e
    · cases e
      exact fill_ok (by assumption)
    · exact first_ok e

theorem stable_choice [Fintype J] (p : Plan J) (z : Table J) (j : Fin cols) :
    choose p (view (rotate j z)) = choose p (view z) := by rw [stable]
#print axioms policy
#print axioms stable_choice
end
end Short2755.Primary.RootGame.Alias29.Column.Top

-- rss41004
