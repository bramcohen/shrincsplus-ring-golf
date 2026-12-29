import RetainIndexedFee2752

namespace RetainPacked2752.PriceCache
set_option autoImplicit false
set_option synthInstance.maxSize 1024

variable {α : Type} {f : α → Nat}

/-- Each key selects one short list of verified input values. -/
structure Cards (f : α → Nat) where
  select : α → List (α × Nat)
  ok : ∀ k, Valid f (select k)

namespace Cards

def leaf (xs : List (α × Nat)) (h : Valid f xs) : Cards f :=
  ⟨fun _ => xs, fun _ => h⟩

def branch (test : α → Bool) (l r : Cards f) : Cards f where
  select k := if test k then l.select k else r.select k
  ok k := by
    split
    · exact l.ok k
    · exact r.ok k

def atKey [DecidableEq α] (c : Cards f) (idx : α → Nat) (k : α) :=
  indexed f k (idx k) (c.select k)

theorem atKey_eq [DecidableEq α] (c : Cards f) (idx : α → Nat) (k : α) :
    c.atKey idx k = f k :=
  indexed_eq _ _ _ _ (c.ok k)

def triangle (a i : Nat) := a*(a+1)/2 + i

def frontPos : Front → Nat
  | (_,_,_,_,_,a,i) => triangle a i

def rearPos : Rear → Nat
  | (_,_,_,_,a,e,i) => triangle e i - triangle a 0

def rankPos : Rank → Nat
  | (_,_,_,_,v) => v

variable {T : Tables}

def cached (F : Cards (readFront T)) (G : Cards (readRear T))
    (P : Cards (readRank T)) : Tables where
  front d m r b g a h := F.atKey frontPos (d,m,r,b,g,a,h)
  rear r l v g a e j := G.atKey rearPos (r,l,v,g,a,e,j)
  rank s p y j v := P.atKey rankPos (s,p,y,j,v)

theorem cached_eq (F : Cards (readFront T)) (G : Cards (readRear T))
    (P : Cards (readRank T)) : cached F G P = T := by
  simp only [cached, atKey_eq, readFront, readRear, readRank]
  <;> rfl

end Cards
end RetainPacked2752.PriceCache
