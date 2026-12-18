import Uniform2754ChainCompactFullEndpoints
import Uniform2754ChainDetailedPaid
namespace Uniform2754.ChainCompact.Full
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 200000

def pair (blob : Blob) (p : Page.Store) (q u b k x y h : ℕ) :=
  let s : Mix.State := ⟨k,x,y,h,0⟩
  validAt blob p q u b s false && validAt blob p q u b s true

def upto (n : ℕ) (f : ℕ → Bool) := (List.range (n+1)).all f

theorem atIndex {n : ℕ} {f : ℕ → Bool} (h : upto n f = true) (i : ℕ) (hi : i ≤ n) :
    f i = true := List.all_eq_true.mp h i (List.mem_range.mpr (by omega))

def sweep (blob : Blob) (p : Page.Store) (q u b : ℕ) :=
  upto (min 8 (Page.cap q)) fun k =>
  upto (if b=0 then 0 else Page.cap q-k) fun x =>
  upto (if b=0 then 0 else Page.cap q-k-x) fun y =>
  upto (if b≤1 then 0 else Page.cap q-k-x-y) fun h =>
    pair blob p q u b k x y h

theorem byPair (blob : Blob) (p : Page.Store) (q u b : ℕ) (hb : b < 11)
    (ok : ∀ s, Page.support p q b s → pair blob p q u b s.k s.x s.y s.h = true) :
    ChainDetailed.Paid blob p q u b := by
  intro s hs
  apply complete blob p q u b s hs hb
  have t := ok s hs
  simp only [pair,Bool.and_eq_true] at t
  intro h
  cases h
  · exact t.1
  · exact t.2

theorem paid (blob : Blob) (p : Page.Store) (q u b : ℕ) (hb : b < 11)
    (ok : sweep blob p q u b = true) : ChainDetailed.Paid blob p q u b := by
  apply byPair _ _ _ _ _ hb
  intro s hs
  have cs := hs.2.1
  have k := hs.1
  have x := hs.2.2.1
  have h := hs.2.2.2.1
  unfold Mix.count at cs
  have a := atIndex ok s.k (by omega)
  have d := atIndex a s.x (by split <;> omega)
  have e := atIndex d s.y (by split <;> omega)
  exact atIndex e s.h (by split <;> omega)

#print axioms paid
end Uniform2754.ChainCompact.Full
