import Uniform2754SmallPanelEnd
namespace Uniform2754.Small.Panel.EndFast
open ChainCompact ChainCompact.Full Short2755.Primary.RootGame.Alias29.Paths
set_option maxHeartbeats 2000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 240000

def kernel (q k x y h : ℕ) : Engine :=
  fun t l => canon l fun a => canon t fun d => fun boost _ =>
    Full.Vector.choose (run Page.Rows.blob q 16 ⟨k,x,y,h,0⟩ d a) a boost

theorem kernel_eq (q k x y h : ℕ) :
    kernel q k x y h = fastEngine Prepared.db Page.Rows.blob (Page.Dataset.store q 16) q 16 10 k x y h := by
  funext t l boost high
  simp only [kernel,fastEngine,canon_eq,jointRole,if_true]
  apply congrArg (fun f => Full.Vector.choose f l boost)
  funext r
  exact eq _ _ _ _ _ _ _ _

def checkAt (q k x y h : ℕ) (high : Bool) :=
  let p := Page.Dataset.store q 16
  if 2^52 ≤ quickCode p q 10 ⟨k,x,y,h,0⟩ high then
    rapid (kernel q k x y h) p q 16 10 k x y h high
  else true

def slice (q k x y : ℕ) :=
  upto (Page.cap q-k-x-y) fun h =>
    checkAt q k x y h false &&
      (if Page.span q 10 ⟨k,x,y,h,0⟩ = 0 then true else checkAt q k x y h true)

theorem slice_eq (q k x y : ℕ) :
    slice q k x y = cohort Prepared.db Page.Rows.blob (Page.Dataset.store q 16) q 16 10 k x y := by
  rw [←efficientEq]
  simp only [slice,checkAt,kernel_eq,efficient,fastEnd,show ¬(10:ℕ)≤1 by decide,if_false]

def band (q k x : ℕ) := upto (Page.cap q-k-x) (slice q k x)

theorem band_eq (q k x : ℕ) : band q k x = stripe q 16 10 k x := by
  unfold stripe band
  rw [if_neg (by decide : (10:ℕ) ≠ 0)]
  apply congrArg
  funext y
  exact slice_eq _ _ _ _
#print axioms band_eq
end Uniform2754.Small.Panel.EndFast
