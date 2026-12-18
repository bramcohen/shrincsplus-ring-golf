import Uniform2754ChainPrefixProofMatRow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse
open Finset Contacts Paths _root_.Alias29.Radix
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000

abbrev Cell := Option ℕ

def Sound (x : Cell) (y : ℕ) := ∀ t, x = some t → y = t

theorem literal (v : ℕ) : Sound (some v) v := by
  intro t h
  exact Option.some.inj h

def add (a b : Cell) : Cell := do
  let x ← a
  let y ← b
  return x+y

def times (a : ℕ) (b : Cell) : Cell :=
  if a=0 then some 0 else b.map (a*·)

variable {a b : Cell} {x y : ℕ}

theorem addOK (p : Sound a x) (q : Sound b y) : Sound (add a b) (x+y) := by
  cases a with
  | none => exact fun _ h => nomatch h
  | some t =>
    cases b with
    | none => exact fun _ h => nomatch h
    | some r =>
      rw [p t rfl,q r rfl]
      exact literal _

theorem timesOK (m : ℕ) (p : Sound a x) : Sound (times m a) (m*x) := by
  unfold times
  split
  · subst m
    rw [zero_mul]
    exact literal _
  cases a with
  | none => exact fun _ h => nomatch h
  | some t => rw [p t rfl]; exact literal _

def series (f : ℕ → Cell) : ℕ → Cell
  | 0 => some 0
  | n+1 => add (series f n) (f n)

theorem seriesOK {f : ℕ → Cell} {g : ℕ → ℕ} (n : ℕ)
    (h : ∀ j < n, Sound (f j) (g j)) :
    Sound (series f n) (∑ j ∈ range n, g j) := by
  induction n with
  | zero => rw [sum_range_zero];exact literal _
  | succ n ih =>
    rw [sum_range_succ]
    exact addOK (ih fun j hj => h j (by omega)) (h n (by omega))

abbrev Slots := Bool → ℕ → ℕ → Cell
def cellAt (S : Slots) (j : ℕ) := S (decide (j%2=1)) ((j%6)/2) (j/6)

def contract (A : Deck) (N k e l : ℕ) (i : Bool) (S : Slots) :=
  series (fun j => times (_root_.Alias29.PairLite.flat (atCell A N k e l i) j)
    (cellAt S j)) ((k+(e+l)+1)*6)

theorem contractOK (A : Deck) (N bits k e l : ℕ) (i : Bool) (S : Slots) (G : Gain)
    (h : ∀ o t r, Sound (S o t r) (G o t r)) :
    Sound (contract A N k e l i S) (applyPacked A bits N k (e+l) i G e) := by
  rw [applyPacked,_root_.Alias29.PairLite.dotEq _ _ _ _ _ _ (by omega)]
  simp only [show e+l-e = l by omega]
  apply seriesOK
  intro j _
  exact timesOK _ (h _ _ _)

#print axioms contractOK
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse
