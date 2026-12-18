import Uniform2754ChainCompactFullWidened
import Uniform2754SmallCharge
import Uniform2754SmallReuse
namespace Uniform2754.Small.Panel
open ChainCompact ChainCompact.Full Short2755.Primary.RootGame.Alias29.Paths
set_option maxHeartbeats 900000
set_option maxRecDepth 24000
set_option exponentiation.threshold 240000

def cache (blob : Blob) (p : Page.Store) (q u b k x y m r : ℕ) (high : Bool) :=
  Widen.fast (Cell.batch (Batch.entries blob p q u b k x y m r high))

def engine (blob : Blob) (p : Page.Store) (q u b k x y : ℕ) : Engine :=
  fun t l => canon l fun a => canon t fun d => fun boost high =>
    Full.Vector.choose (fun r => canon (d+a) fun m => cache blob p q u b k x y m r high) a boost

theorem engine_eq (blob : Blob) (p : Page.Store) (q u b : ℕ) (s : Mix.State) (hb : b≠10) :
    engine blob p q u b s.k s.x s.y = Full.Widened.amount blob p q u b s := by
  funext t l boost high
  simp only [engine,canon_eq,Full.Widened.amount,Full.Widened.vector,hb,if_false,cache]

def row (blob : Blob) (p : Page.Store) (q u b k x y h : ℕ) (high : Bool) :=
  let s : Mix.State := ⟨k,x,y,h,0⟩
  if 2^52 ≤ Page.code p q b s high then
    check (engine blob p q u b k x y) p q u b s high
  else true

def group (blob : Blob) (p : Page.Store) (q u b k x y : ℕ) :=
  upto (if b≤1 then 0 else Page.cap q-k-x-y) fun h =>
    row blob p q u b k x y h false && row blob p q u b k x y h true

theorem unpack (blob : Blob) (p : Page.Store) (q u b : ℕ) (s : Mix.State) (hb : b≠10)
    (hs : Page.support p q b s) (ok : group blob p q u b s.k s.x s.y = true) :
    ∀ i < 66, ∀ high, Page.present p q b s high → accepts blob p q u b s i high = true := by
  intro i hi high h
  have sum := hs.2.1
  have zero := hs.2.2.2.1
  unfold Mix.count at sum
  have both := atIndex ok s.h (by split <;> omega)
  simp only [Bool.and_eq_true] at both
  have sel : row blob p q u b s.k s.x s.y s.h high = true :=
    by cases high; exact both.1; exact both.2
  change 2^52 ≤ Page.code p q b ⟨s.k,s.x,s.y,s.h,0⟩ high at h
  unfold row at sel
  dsimp only at sel
  rw [if_pos h,engine_eq _ _ _ _ _ s hb] at sel
  have e : check (Full.Widened.amount blob p q u b s) p q u b s high = true := sel
  exact paid (v:=Full.Widened.amount blob p q u b s) (Full.Widened.amount_eq blob p q u b s) high e i hi
#print axioms unpack
end Uniform2754.Small.Panel
