import RetainStartParts2752

namespace RetainPacked2752.First64
open RetainBatch2752
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

abbrev Rate := Nat → Nat → Nat → Bool → Fin 4 → Nat

def original : Rate := fun k e l h t => directMatrix 64 1 k e l false false h t

def pick (a b c d : Nat) (t : Fin 4) :=
  if t.val=0 then a else if t.val=1 then b else if t.val=2 then c else d

structure Line (k e l : Nat) (h : Bool) where
  get : Fin 4 → Nat
  ok : get = original k e l h

def line (k e l : Nat) (h : Bool) (a b c d : Nat)
    (ha : directMatrix 64 1 k e l false false h 0 = a)
    (hb : directMatrix 64 1 k e l false false h 1 = b)
    (hc : directMatrix 64 1 k e l false false h 2 = c)
    (hd : directMatrix 64 1 k e l false false h 3 = d) : Line k e l h where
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

def put (book : Book) (k e l : Nat) (data : ∀ h, Line k e l h) : Book where
  get := fun x y z h =>
    if x=k ∧ y=e ∧ z=l then (data h).get else book.get x y z h
  ok := by
    funext x y z h
    split
    · rename_i heq
      obtain ⟨rfl,rfl,rfl⟩ := heq
      exact (data h).ok
    · rw [book.ok]


def sharedLane (book : Book) (u b k e l : Nat) (i j h : Bool) (t : Fin 4) :=
  if u=64 ∧ b=1 ∧ i=false ∧ j=false then
    widen (book.get k e l h t) (k+e+l+1)
  else cacheLane u b k e l i j h t

theorem sharedLane_eq (book : Book) : sharedLane book = cacheLane := by
  funext u b k e l i j h t
  rw [sharedLane]
  split
  · rename_i hit
    obtain ⟨rfl,rfl,rfl,rfl⟩ := hit
    rw [book.ok, cacheLane_eq]
    rfl
  · rfl

def sharedBill (book : Book) (u b k n : Nat) (i j : Bool) (V : Nat → Nat) (h : Bool) (t : Fin 4) :=
  if n ≤ 5 then
    add (fun e => pay (V e) (sharedLane book u b k e (n-e) i j h t)) (n+1)
  else
    add (fun e => pay (V e) (matrix true u b e (n-e) i j h t.val)) (n+1) *
      stretch b k

def sharedRow (book : Book) (u b q n : Nat) (w : State) (i j : Bool) (V : Nat → Nat) :=
  emit q (w.k+n) w ((den u b)^(q-n) * (16*Alias29.FastRows.radix b)^(q-(w.k+n)))
    (sharedBill book u b w.k n i j V)

def sharedSplit (book : Book) (u b q n : Nat) (w : State) (i j : Bool) (V : Nat → Nat) :=
  sharedRow book u b q n w i j (fun e => V e % 2^590) ++
    scale (2^590) (sharedRow book u b q n w i j (fun e => V e / 2^590))

def sharedVec (book : Book) (u b q : Nat) (a : Row) (V : Vec) : Batch Output :=
  if a.k+a.x+a.n ≤ q then
    if fitsVec V (2^590) (a.n+1) then
      sharedRow book u b q a.n a.window a.inc a.seen V
    else if fitsVec V (2^1180-1) (a.n+1) then
      sharedSplit book u b q a.n a.window a.inc a.seen V
    else
      concat (fun e => scale (V e) (sharedRow book u b q a.n a.window a.inc a.seen (basis e)))
        (a.n+1)
  else []

theorem sharedBill_eq (book : Book) : sharedBill book = cachedBill := by
  unfold sharedBill cachedBill
  rw [sharedLane_eq]

theorem sharedRow_eq (book : Book) : sharedRow book = cachedRow := by
  unfold sharedRow cachedRow
  rw [sharedBill_eq]

theorem sharedSplit_eq (book : Book) : sharedSplit book = cachedSplit := by
  unfold sharedSplit cachedSplit
  rw [sharedRow_eq]

theorem sharedVec_eq (book : Book) : sharedVec book = cachedVec := by
  unfold sharedVec cachedVec
  rw [sharedSplit_eq, sharedRow_eq]


def keep (book : Book) (c m : Nat) (xs : Bundles Row) :=
  radix stateIndex 27 (render (sharedVec book 64 1 6)
    (xs.filter fun x => decide (c = x.1.k+x.1.n ∧ m ≤ min x.1.k 5 ∧ min x.1.k 5 ≤ m)))

theorem keep_eq (book : Book) (c m : Nat) : keep book c m = Products.keepBand 64 6 c m m := by
  unfold keep Products.keepBand
  rw [sharedVec_eq]

end RetainPacked2752.First64
