import Uniform2754SmallPanelRapid
import Uniform2754ChainCompactFullFiscalPrune

namespace Uniform2754.ChainCompact.Full.Daily
open Uniform2754.Small Uniform2754.Small.Panel Short2755.Primary.RootGame.Alias29.Paths
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 240000

def book : Fiscal.Book := fun q u b k => ⟨Fiscal.stored q u b k,rfl⟩

def charge (v : Engine) (p : Page.Store) (q u b k x y h : ℕ) (high : Bool) :=
  let s : Mix.State := ⟨k,x,y,h,0⟩
  let c := ChainDetailed.rates q u b (Full.A u b k) s
  let w := if high then Page.span q b s else 0
  let fixed := flat (Fiscal.fast book c q u b k x y h w)
  let varying := weigh c w (min 4 (8-k)) (fun l t => canon l fun j => canon t fun a => detail v q u b s j a)
  let d := c.d^c.N
  ok (plus (plus fixed varying) (scale (d*w) (boostBill v q u b s)))
    (scale d (plus (scale c.A (quickTarget p q b s high)) (scale (2*w) (first v q u b s))))


theorem chargeEq (v : Engine) (p : Page.Store) (q u b k x y h : ℕ) (high : Bool) :
    charge v p q u b k x y h high = Panel.rapid v p q u b k x y h high := by
  simp only [charge,Panel.rapid,Fiscal.fast_eq]

def entry (db : Prepared.Directory) (blob : Blob) (p : Page.Store)
    (q u b k x y h : ℕ) (high : Bool) :=
  if 2^52 ≤ quickCode p q b ⟨k,x,y,h,0⟩ high then
    charge (fastEngine db blob p q u b k x y h) p q u b k x y h high
  else true

def batch (db : Prepared.Directory) (blob : Blob) (p : Page.Store) (q u b k x y : ℕ) :=
  upto (if b≤1 then 0 else Page.cap q-k-x-y) fun h =>
    entry db blob p q u b k x y h false &&
      (if Page.span q b ⟨k,x,y,h,0⟩ = 0 then true else entry db blob p q u b k x y h true)

theorem batchEq (db : Prepared.Directory) (blob : Blob) (p : Page.Store) (q u b k x y : ℕ) :
    batch db blob p q u b k x y = efficient db blob p q u b k x y := by
  simp only [batch,efficient,entry,fastEnd,chargeEq]

def stripe (q u b k x : ℕ) :=
  upto (if b=0 then 0 else Page.cap q-k-x) fun y =>
    batch Prepared.db Page.Rows.blob (Page.Dataset.store q u) q u b k x y

def line (q u b k : ℕ) :=
  upto (if b=0 then 0 else Page.cap q-k) (stripe q u b k)

def page (q u b : ℕ) := upto (min 8 (Page.cap q)) (line q u b)

theorem stripeEq (q u b k x : ℕ) : stripe q u b k x = Panel.stripe q u b k x := by
  rw [←Panel.stripeEq]
  simp only [stripe,accelerated,batchEq]

theorem lineEq (q u b k : ℕ) : line q u b k = Panel.sectionAt q u b k := by
  rw [line,Panel.sectionAt,funext (stripeEq q u b k)]

theorem pageEq (q u b : ℕ) : page q u b = Panel.pageAt q u b := by
  rw [page,Panel.pageAt,funext (lineEq q u b)]

#print axioms pageEq
end Uniform2754.ChainCompact.Full.Daily
