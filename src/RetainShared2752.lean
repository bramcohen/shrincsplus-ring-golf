import RetainRankTable2752
import RetainColumnBands2752

namespace RetainPacked2752.Lookup
open RetainBatch2752
set_option autoImplicit false

def sharedLane (book : Book) (u b k e l : Nat) (i j h : Bool) (t : Fin 4) :=
  if kind u b = 4 then
    withNat k fun x => withNat e fun y => withNat l fun z =>
    openBool i fun a => openBool j fun c =>
    widen (code book x y z a c h t) (x+y+z+1)
  else cacheLane u b k e l i j h t

theorem sharedLane_eq (book : Book) : sharedLane book = cacheLane := by
  funext u b k e l i j h t
  rw [sharedLane]
  split
  · rename_i hk
    have hn (n : Nat) (f : Nat → Nat) : withNat n f = f n := by cases n <;> rfl
    have hb (a : Bool) (f : Bool → Nat) : openBool a f = f a := by cases a <;> rfl
    simp only [hn, hb, code_eq, cacheLane_eq, directLane, hk]
    <;> rfl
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

def sharedRows (book : Book) (u b q : Nat) := bundle rowIndex 26 (sharedVec book u b q)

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

theorem sharedRows_eq (book : Book) : sharedRows book = cachedRows := by
  unfold sharedRows cachedRows
  rw [sharedVec_eq]

def part (book : Book) (u b q : Nat) (p : Column → Bool) (xs : Batch Column) :=
  radix stateIndex 27 (sharedRows book u b q (xs.filter fun x => p x.1))

theorem part_eq (book : Book) : part book = Products.slice := by
  unfold part Products.slice
  rw [sharedRows_eq]

end RetainPacked2752.Lookup
