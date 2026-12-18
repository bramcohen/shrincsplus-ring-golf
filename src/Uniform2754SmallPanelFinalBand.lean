import Uniform2754SmallPanelPadRows
import Uniform2754ChainCompactFullDaily
namespace Uniform2754.Small.Panel.EndFast
open ChainCompact ChainCompact.Full Short2755.Primary.RootGame.Alias29.Paths
set_option maxHeartbeats 2400000
set_option maxRecDepth 32000
set_option exponentiation.threshold 240000
set_option Elab.async false

def rowAt (db : Dictionary) (q : ℕ) (s : Mix.State) (t l r : ℕ) :=
  let os := End.cells (s.k+(t+l)) (Page.Rows.blob (Packed.shape 16 10) s.k r (t+l))
  (os.map (lookup db q s t l)).sum

theorem atEq (db : Dictionary) (q : ℕ) (s : Mix.State) (t l r : ℕ) :
    rowAt db q s t l r = run Page.Rows.blob q 16 s t l r := by
  rw [rowAt,run,funext (lookupEq db q s t l)]

def compute (db : Dictionary) (q k x y h : ℕ) : Engine :=
  fun t l => canon l fun a => canon t fun d => fun boost _ =>
    Full.Vector.choose (rowAt db q ⟨k,x,y,h,0⟩ d a) a boost

theorem compute_eq (db : Dictionary) (q k x y h : ℕ) :
    compute db q k x y h = kernel q k x y h := by
  funext t l boost high
  simp only [compute,kernel,canon_eq,funext (atEq db q _ _ _)]

def test (db : Dictionary) (q k x y h : ℕ) (high : Bool) :=
  let p := Page.Dataset.store q 16
  if 2^52 ≤ quickCode p q 10 ⟨k,x,y,h,0⟩ high then
    Daily.charge (compute db q k x y h) p q 16 10 k x y h high
  else true

def caseAt (db : Dictionary) (q k x y : ℕ) :=
  upto (Page.cap q-k-x-y) fun h =>
    test db q k x y h false &&
      (if Page.span q 10 ⟨k,x,y,h,0⟩ = 0 then true else test db q k x y h true)

theorem case_eq (db : Dictionary) (q k x y : ℕ) :
    caseAt db q k x y = slice q k x y := by
  simp only [caseAt,slice,test,checkAt,compute_eq,Daily.chargeEq]

def finalBand (db : Dictionary) (q k x : ℕ) := upto (Page.cap q-k-x) (caseAt db q k x)

theorem finalBand_eq (db : Dictionary) (q k x : ℕ) :
    finalBand db q k x = stripe q 16 10 k x := by
  rw [←band_eq,finalBand,band,funext (case_eq db q k x)]
#print axioms finalBand_eq
end Uniform2754.Small.Panel.EndFast
