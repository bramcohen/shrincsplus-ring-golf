import Alias29WaveArea
namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave
open Finset _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
variable {H : Type} [Fintype H] {p : Tapes H} {f : FrameOf} {q z t h w i : ℕ} {x : ℤ} {a : H}
def amount (w h i : ℕ) (x : ℤ) :=
  let d := size (h-i-1)
  (min (w:ℤ) ((2*x+1)*d) - max 0 ((2*x-1)*d)).toNat
theorem amountEq (m : f.marker p t i x a) (hi : i < h) (hh : h ≤ 10) :
    (allot f p t h w a).card = amount w h i x := by
  let d := size (h-i-1)
  have e : allot f p t h w a =
      Ico (max 0 ((2*x-1)*d)) (min (w:ℤ) ((2*x+1)*d)) := by
    ext y
    rw [mem_Ico,max_le_iff,lt_min_iff,allot,mem_filter,mem_Ico]
    constructor
    · rintro ⟨⟨b,c⟩,j,l,u,n,k⟩
      obtain ⟨rfl,rfl⟩ := FrameOf.oneMark m n (by omega) (by omega)
      exact ⟨⟨b,k.1⟩,c,k.2⟩
    rintro ⟨⟨b,c⟩,g,k⟩
    exact ⟨⟨b,g⟩,i,hi,x,m,c,k⟩
  rw [e,Int.card_Ico]
  rfl
def residual (q z t h w : ℕ) := if t+h=46 then 0 else window q z (46-(t+h)) w
theorem excess (j : Joined p (46-t) t f.site) (v : ¬Visited p t f.site)
    (e : t+h ≤ 46) (pos : 0<t+h) (hw : w ≤ 2049) (l : (w:ℤ) ≤ size h)
    (hq : Fintype.card H ≤ q) (check : valid q z) (d : ℕ) :
    w-residual q z t h w-q*d ≤ ∑ a, ((allot f p t h w a).card-d) := by
  have r := unpaid j v e pos hw l hq check
  have y := area (f:=f) (p:=p) (t:=t) (h:=h) (w:=w)
  have u := sum_le_sum (s:=(univ : Finset H)) (fun a _ =>
    show (allot f p t h w a).card ≤ d+((allot f p t h w a).card-d) by omega)
  rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul] at u
  have b := Nat.mul_le_mul_right d hq
  unfold residual
  omega
theorem widthLimit (w h i : ℕ) (x : ℤ) (hi : i<h) :
    amount w h i x ≤ 2^(h-i) := by
  unfold amount
  dsimp only
  conv_rhs => rw [show h-i=(h-i-1)+1 by omega,pow_succ]
  have e : size (h-i-1)=((2^(h-i-1):ℕ):ℤ) := by simp [size]
  rw [Int.add_mul,Int.sub_mul,Int.one_mul,e]
  omega
#print axioms excess
#print axioms amountEq
end
end Short2755.Primary.RootGame.Alias29.Contacts.Wave
