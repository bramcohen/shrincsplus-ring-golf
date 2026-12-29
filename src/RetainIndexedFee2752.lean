import RetainPriceCache2752

namespace RetainPacked2752.PriceCache
set_option autoImplicit false
set_option synthInstance.maxSize 1024

variable {α : Type}

theorem Valid.member {f : α → Nat} {xs : List (α × Nat)} (ok : Valid f xs)
    {z : α × Nat} (h : z ∈ xs) : z.2 = f z.1 := by
  unfold Valid at ok
  rw [← ok] at h
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
  rfl

def indexed [DecidableEq α] (f : α → Nat) (key : α) (i : Nat) (xs : List (α × Nat)) :=
  match xs[i]? with
  | none => f key
  | some z => if z.1 = key then z.2 else f key

theorem indexed_eq [DecidableEq α] (f : α → Nat) (key : α) (i : Nat)
    (xs : List (α × Nat)) (ok : Valid f xs) : indexed f key i xs = f key := by
  unfold indexed
  split
  · rfl
  · rename_i z hz
    split
    · rename_i e
      rw [← e]
      exact ok.member (List.mem_of_getElem? hz)
    · rfl

def patchAt (T : Tables) (F : List (Front × Nat)) (G : List (Rear × Nat))
    (P : List (Rank × Nat)) (I : Front → Nat) (J : Rear → Nat) (K : Rank → Nat) :
    Tables where
  front d m r b g a h :=
    let k := (d,m,r,b,g,a,h)
    indexed (readFront T) k (I k) F
  rear r l v g a e j :=
    let k := (r,l,v,g,a,e,j)
    indexed (readRear T) k (J k) G
  rank s p y j v :=
    let k := (s,p,y,j,v)
    indexed (readRank T) k (K k) P

theorem patchAt_eq (T : Tables) (F : List (Front × Nat)) (G : List (Rear × Nat))
    (P : List (Rank × Nat)) (I : Front → Nat) (J : Rear → Nat) (K : Rank → Nat)
    (hf : Valid (readFront T) F) (hg : Valid (readRear T) G) (hp : Valid (readRank T) P) :
    patchAt T F G P I J K = T := by
  unfold patchAt
  simp only [indexed_eq _ _ _ F hf, indexed_eq _ _ _ G hg, indexed_eq _ _ _ P hp,
    readFront, readRear, readRank]
  <;> rfl

end RetainPacked2752.PriceCache
