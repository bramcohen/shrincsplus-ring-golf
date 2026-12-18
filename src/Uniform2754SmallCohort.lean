import Uniform2754SmallAdapter
namespace Uniform2754.Small.Panel
open ChainCompact ChainCompact.Full Short2755.Primary.RootGame.Alias29.Paths
set_option maxHeartbeats 1450000
set_option maxRecDepth 22000
set_option exponentiation.threshold 220000

def radBill (q u b k m e : ℕ) := canon m fun i => Full.fee q u b k i e

def spillAt (q u b k x y h l t : ℕ) :=
  if k+(t+l)>8 ∨ detailed q b ⟨k,x,y,h,0⟩ t l then 0 else
    4^l*radBill q u b k (t+l) (2*(x+y)+h-l)

def excess (q u b k c m : ℕ) :=
  if k+m>8 then radBill q u b k m c else 0

def fixedCost (c : Selection.Rates) (q u b k x y h w : ℕ) :=
  Selection.pick c.p c.d 4 c.N c.N (c.h+w) (excess q u b k (2*(x+y)+h)) +
    Clip.clipped c w (8-k) (spillAt q u b k x y h)

theorem costEq (c : Selection.Rates) (q u b : ℕ) (s : Mix.State) (w : ℕ) :
    fixedCost c q u b s.k s.x s.y s.h w = Clip.scalar c q u b s w := by
  unfold fixedCost Clip.scalar excess spillAt Clip.spill Full.Z radBill
  simp only [canon_eq,detailed]
  rfl

def reduced (v : Engine) (p : Page.Store) (q u b k x y h : ℕ) (high : Bool) :=
  let s : Mix.State := ⟨k,x,y,h,0⟩
  let c := ChainDetailed.rates q u b (Full.A u b k) s
  let w := if high then Page.span q b s else 0
  let fixed := flat (fixedCost c q u b k x y h w)
  let varying := weigh c w (min 4 (8-k)) (fun l t => canon l fun j => canon t fun a => detail v q u b s j a)
  let d := c.d^c.N
  ok (plus (plus fixed varying) (scale (d*w) (boostBill v q u b s)))
    (scale d (plus (scale c.A (target p q b s high)) (scale (2*w) (first v q u b s))))

theorem reducedEq (v : Engine) (p : Page.Store) (q u b : ℕ) (s : Mix.State) (high : Bool) :
    reduced v p q u b s.k s.x s.y s.h high = check v p q u b s high := by
  simp only [reduced,check,canon_eq,costEq]
  rfl

def endpoint (db : Prepared.Directory) (blob : Blob) (p : Page.Store)
    (q u b k x y h : ℕ) (high : Bool) :=
  let s : Mix.State := ⟨k,x,y,h,0⟩
  if 2^52 ≤ Page.code p q b s high then
    reduced (fastEngine db blob p q u b k x y h) p q u b k x y h high
  else true

def cohort (db : Prepared.Directory) (blob : Blob) (p : Page.Store) (q u b k x y : ℕ) :=
  upto (if b≤1 then 0 else Page.cap q-k-x-y) fun h =>
    endpoint db blob p q u b k x y h false && endpoint db blob p q u b k x y h true

theorem pricesFrom (db : Prepared.Directory) (blob : Blob) (p : Page.Store)
    (q u b : ℕ) (s : Mix.State) (good : Prepared.Good blob db)
    (hs : Page.support p q b s) (hc : cohort db blob p q u b s.k s.x s.y = true) :
    ∀ i < 66, ∀ high, Page.present p q b s high → accepts blob p q u b s i high = true := by
  intro i hi high h
  have sum := hs.2.1
  have zero := hs.2.2.2.1
  unfold Mix.count at sum
  have both := atIndex hc s.h (by split <;> omega)
  simp only [Bool.and_eq_true] at both
  have sel : endpoint db blob p q u b s.k s.x s.y s.h high = true :=
    by cases high; exact both.1; exact both.2
  change 2^52 ≤ Page.code p q b ⟨s.k,s.x,s.y,s.h,0⟩ high at h
  unfold endpoint at sel
  dsimp only at sel
  rw [if_pos h,reducedEq _ p q u b s high] at sel
  exact paid (fastGood db blob p q u b s good) high sel i hi

theorem allRows (db : Prepared.Directory) (blob : Blob) (p : Page.Store)
    (q u b : ℕ) (good : Prepared.Good blob db)
    (avail : ∀ s, Page.support p q b s → ChainDetailed.Available blob p q u b s)
    (checked : ∀ k x y, k ≤ min 8 (Page.cap q) → x ≤ (if b=0 then 0 else Page.cap q-k) →
       y ≤ (if b=0 then 0 else Page.cap q-k-x) → cohort db blob p q u b k x y = true) :
    ChainDetailed.Paid blob p q u b := by
  intro s hs
  have c := hs.2.1
  have K := hs.1
  have z := hs.2.2.1
  unfold Mix.count at c
  exact ⟨avail s hs,pricesFrom db blob p q u b s good hs
    (checked _ _ _ (by omega) (by split <;> omega) (by split <;> omega))⟩
#print axioms allRows
end Uniform2754.Small.Panel
