import Uniform2754ChainCompactFullFiscalPacked
namespace Uniform2754.ChainCompact.Full.Fiscal
open Uniform2754.Small Short2755.Primary.RootGame.Alias29.Paths
set_option maxHeartbeats 1300000
set_option maxRecDepth 20000
set_option exponentiation.threshold 200000

def stored (q u b k : ℕ) := (List.range (q-k+1)).map (rad q u b k)
abbrev Row (q u b k : ℕ) := {v : List ℕ // v = stored q u b k}
abbrev Book := ∀ q u b k : ℕ, Row q u b k

def amount (book : Book) (q u b k m : ℕ) :=
  if m ≤ q-k then ((book q u b k).val[m]?).getD 0 else rad q u b k m

theorem amount_eq (book : Book) (q u b k m : ℕ) :
    amount book q u b k m = rad q u b k m := by
  unfold amount
  split
  · rename_i h
    rw [(book q u b k).property]
    have hi : m < (List.range (q-k+1)).length := by simp;omega
    simp [stored,List.getElem?_eq_getElem hi]
  rfl

def factor (u b k e : ℕ) := 4 * End.F * D u b k 4 * 111^e * 100^(27-e)
def rate (book : Book) (q u b k m : ℕ) :=
  canon m fun i => amount book q u b k i
def high (book : Book) (q u b k m : ℕ) :=
  if k+m>8 then rate book q u b k m else 0
def spill (book : Book) (q u b k x y h l t : ℕ) :=
  if k+(t+l)>8 ∨ detailed q b ⟨k,x,y,h,0⟩ t l then 0 else
    4^l * (factor u b k (2*(x+y)+h-l) * rate book q u b k (t+l))

def fixed (book : Book) (c : Selection.Rates) (q u b k x y h w : ℕ) :=
  (canon (c.h+w) fun z =>
    payment c.p c.d c.N z (factor u b k (2*(x+y)+h)) (high book q u b k)) +
    Clip.clipped c w (8-k) (spill book q u b k x y h)

theorem factor_eq (book : Book) (q u b k m e : ℕ) :
    factor u b k e * rate book q u b k m = Panel.radBill q u b k m e := by
  simp only [factor,rate,canon_eq,Panel.radBill,amount_eq,fee]
  ring

theorem fixed_eq (book : Book) (c : Selection.Rates) (q u b k x y h w : ℕ) :
    fixed book c q u b k x y h w = Panel.fixedCost c q u b k x y h w := by
  have spillEq : spill book q u b k x y h = Panel.spillAt q u b k x y h := by
    funext l t
    simp only [spill,Panel.spillAt,factor_eq]
  have highEq (e : ℕ) :
      (fun m => factor u b k e * high book q u b k m) = Panel.excess q u b k e := by
    funext m
    unfold high Panel.excess
    split <;> simp only [factor_eq,mul_zero]
  rw [fixed,Panel.fixedCost,canon_eq,payment_eq,highEq,spillEq]

#print axioms fixed_eq
end Uniform2754.ChainCompact.Full.Fiscal
