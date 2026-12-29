import RetainCached2752

namespace RetainPacked2752.Lookup
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

abbrev Rate := Nat → Nat → Nat → Bool → Bool → Fin 4 → Nat

def original : Rate := fun k e l i h t => directMatrix 16 2 k e l i true h t

def pick (a b c d : Nat) (t : Fin 4) :=
  if t.val=0 then a else if t.val=1 then b else if t.val=2 then c else d

structure Line (k e l : Nat) (i h : Bool) where
  get : Fin 4 → Nat
  ok : get = original k e l i h

def line (k e l : Nat) (i h : Bool) (a b c d : Nat)
    (ha : directMatrix 16 2 k e l i true h 0 = a)
    (hb : directMatrix 16 2 k e l i true h 1 = b)
    (hc : directMatrix 16 2 k e l i true h 2 = c)
    (hd : directMatrix 16 2 k e l i true h 3 = d) : Line k e l i h where
  get := pick a b c d
  ok := by
    funext t
    have ht : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
    rcases ht with rfl|rfl|rfl|rfl
    · exact ha.symm
    · exact hb.symm
    · exact hc.symm
    · exact hd.symm

structure Book where
  get : Rate
  ok : get = original

def empty : Book := ⟨original,rfl⟩

def put (book : Book) (k e l : Nat) (data : ∀ i h, Line k e l i h) : Book where
  get := fun x y z i h =>
    if x=k ∧ y=e ∧ z=l then (data i h).get else book.get x y z i h
  ok := by
    funext x y z i h
    split
    · rename_i heq
      obtain ⟨rfl,rfl,rfl⟩ := heq
      exact (data i h).ok
    · rw [book.ok]

def start (f : Bool → Fin 4 → Nat) (h : Bool) (t : Fin 4) :=
  if h = false ∧ t.val < 2 then 0 else f h t

theorem start_eq (k e l : Nat) (h : Bool) (t : Fin 4) :
    start (original k e l false) h t = directMatrix 16 2 k e l false false h t := by
  have ht : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
  cases h <;> rcases ht with rfl|rfl|rfl|rfl <;> rfl

def code (book : Book) (k e l : Nat) (i j h : Bool) (t : Fin 4) :=
  if j then book.get k e l i h t
  else if i then directMatrix 16 2 k e l i j h t
  else start (book.get k e l false) h t

theorem code_eq (book : Book) (k e l : Nat) (i j h : Bool) (t : Fin 4) :
    code book k e l i j h t = directMatrix 16 2 k e l i j h t := by
  rw [code, book.ok]
  cases j
  · cases i
    · exact start_eq k e l h t
    · rfl
  · rfl

end RetainPacked2752.Lookup
