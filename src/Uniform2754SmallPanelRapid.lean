import Uniform2754SmallPanelTarget
import Uniform2754SmallPanelSweep
namespace Uniform2754.Small.Panel
open ChainCompact ChainCompact.Full Short2755.Primary.RootGame.Alias29.Paths
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 240000
def rapid (v : Engine) (p : Page.Store) (q u b k x y h : ℕ) (high : Bool) :=
  let s : Mix.State := ⟨k,x,y,h,0⟩
  let c := ChainDetailed.rates q u b (Full.A u b k) s
  let w := if high then Page.span q b s else 0
  let fixed := flat (fixedCost c q u b k x y h w)
  let varying := weigh c w (min 4 (8-k)) (fun l t => canon l fun j => canon t fun a => detail v q u b s j a)
  let d := c.d^c.N
  ok (plus (plus fixed varying) (scale (d*w) (boostBill v q u b s)))
    (scale d (plus (scale c.A (quickTarget p q b s high)) (scale (2*w) (first v q u b s))))


theorem rapidEq (v : Engine) (p : Page.Store) (q u b k x y h : ℕ) (high : Bool) :
    rapid v p q u b k x y h high = reduced v p q u b k x y h high := by
  simp only [rapid,reduced,target_eq]

def fastEnd (db : Prepared.Directory) (blob : Blob) (p : Page.Store)
    (q u b k x y h : ℕ) (high : Bool) :=
  if 2^52 ≤ quickCode p q b ⟨k,x,y,h,0⟩ high then
    rapid (fastEngine db blob p q u b k x y h) p q u b k x y h high
  else true

def efficient (db : Prepared.Directory) (blob : Blob) (p : Page.Store) (q u b k x y : ℕ) :=
  upto (if b≤1 then 0 else Page.cap q-k-x-y) fun h =>
    fastEnd db blob p q u b k x y h false &&
      (if Page.span q b ⟨k,x,y,h,0⟩ = 0 then true else fastEnd db blob p q u b k x y h true)

theorem zeroCode (p : Page.Store) (q b : ℕ) (s : Mix.State) (h : Page.span q b s = 0) :
    Page.code p q b s true = Page.code p q b s false := by
  by_cases hb : b < 3
  · simp [Page.code,Page.address,show ¬3≤b by omega]
  rw [Page.span,if_neg hb] at h
  simp [Page.code,Page.address,End.page,h]

theorem efficientEq (db : Prepared.Directory) (blob : Blob) (p : Page.Store) (q u b k x y : ℕ) :
    efficient db blob p q u b k x y = cohort db blob p q u b k x y := by
  unfold efficient cohort
  apply congrArg
  funext h
  simp only [fastEnd,quickEq,rapidEq,endpoint]
  by_cases hz : Page.span q b ⟨k,x,y,h,0⟩ = 0
  · have same : Page.lane p q b ⟨k,x,y,h,0⟩ true = Page.lane p q b ⟨k,x,y,h,0⟩ false := by
      funext i
      simp only [Page.lane,Page.shape,Page.tag,zeroCode _ _ _ _ hz]
    simp [reduced,target,same,hz,zeroCode _ _ _ _ hz]
  · simp [hz]

def accelerated (q u b k x : ℕ) :=
  upto (if b=0 then 0 else Page.cap q-k-x) fun y =>
    efficient Prepared.db Page.Rows.blob (Page.Dataset.store q u) q u b k x y

theorem stripeEq (q u b k x : ℕ) : accelerated q u b k x = stripe q u b k x := by
  simp only [accelerated,stripe,efficientEq]
#print axioms stripeEq
end Uniform2754.Small.Panel
