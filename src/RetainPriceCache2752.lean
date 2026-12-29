import RetainTables2752

namespace RetainPacked2752.PriceCache
set_option autoImplicit false
set_option synthInstance.maxSize 512

abbrev Front := Fin 4 × Nat × Nat × Nat × Bool × Nat × Nat
abbrev Rear := Nat × Nat × Nat × Bool × Nat × Nat × Nat
abbrev Rank := Nat × Nat × Nat × Nat × Nat

def readFront (T : Tables) : Front → Nat
  | (d,m,r,b,g,a,h) => T.front d m r b g a h

def readRear (T : Tables) : Rear → Nat
  | (r,l,v,g,a,e,j) => T.rear r l v g a e j

def readRank (T : Tables) : Rank → Nat
  | (s,p,y,j,v) => T.rank s p y j v

variable {α : Type}

def Valid (f : α → Nat) (xs : List (α × Nat)) :=
  xs.map (fun x => (x.1, f x.1)) = xs

theorem Valid.append {f : α → Nat} {xs ys : List (α × Nat)}
    (a : Valid f xs) (b : Valid f ys) : Valid f (xs ++ ys) := by
  unfold Valid at *
  rw [List.map_append, a, b]

def lookup [DecidableEq α] (f : α → Nat) (a : α) : List (α × Nat) → Nat
  | [] => f a
  | (k,v)::xs => if k = a then v else lookup f a xs

theorem lookup_eq [DecidableEq α] (f : α → Nat) (a : α)
    (xs : List (α × Nat)) (ok : Valid f xs) : lookup f a xs = f a := by
  unfold Valid at ok
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨k,v⟩
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq, true_and] at ok
    rw [lookup, ih ok.2]
    split
    · subst a
      exact ok.1.symm
    · rfl

def patch (T : Tables) (F : List (Front × Nat)) (G : List (Rear × Nat))
    (P : List (Rank × Nat)) : Tables where
  front d m r b g a h := lookup (readFront T) (d,m,r,b,g,a,h) F
  rear r l v g a e j := lookup (readRear T) (r,l,v,g,a,e,j) G
  rank s p y j v := lookup (readRank T) (s,p,y,j,v) P

theorem patch_eq (T : Tables) (F : List (Front × Nat)) (G : List (Rear × Nat))
    (P : List (Rank × Nat)) (hf : Valid (readFront T) F) (hg : Valid (readRear T) G)
    (hp : Valid (readRank T) P) : patch T F G P = T := by
  unfold patch
  simp only [lookup_eq _ _ F hf, lookup_eq _ _ G hg, lookup_eq _ _ P hp,
    readFront, readRear, readRank]
  <;> rfl

end RetainPacked2752.PriceCache
