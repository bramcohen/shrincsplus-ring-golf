import Uniform2754IncompleteWaveAligned
import Uniform2754IncompleteWaveMaskFactor
import Uniform2754IncompleteWaveRefine
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
open Terminal
open _root_.Uniform2754.IncompleteLaw (spec28 spec32)

namespace Itinerary
variable {k : Fin 3} {B : ℕ} {r : Ticket} {b : Bucket n}
variable (i : Itinerary n)

def middle (B : ℕ) (m : MaskRow i.own) :=
  Masks.ind (B = 28 → aligned i.first.u.owners i.first.u.x m)

def residual (k : Fin 3) (B : ℕ) (e : Shape n) (z : EndRow i.own) :=
  ∃ r b, i.matched k B r b ∧ snapshot k B i.own i.late r b = e ∧
    z none = GuardTile.digit r.2 ∧ ∀ a : i.own, z (some a) = GuardTile.digit (b a.val).2

def maskCost (B : ℕ) : ℚ :=
  (if B = 28 then midPrice i.first.u.owners i.first.u.x else 1) *
    (maskPrice i.last.u.owners i.last.u.x * (maskPrice i.at36 i.x.runs * maskPrice i.at40 i.y.runs))

theorem rankBound (mid : Matches spec28 midCode) (lastOk : Matches spec32 lastCode)
    (branch : B = 28 ∨ B = 32) (hit : i.matched k B r b) (e : Shape n) :
    probability (offer k B (i,e)).test ≤ i.maskCost B * probability (i.residual k B e) := by
  let a := i.middle B
  let v := fun m : MaskRow i.own => Masks.ind (aligned i.last.u.owners i.last.u.x m)
  let x := fun m : MaskRow i.own => Masks.ind (aligned i.at36 i.x.runs m)
  let y := fun m : MaskRow i.own => Masks.ind (aligned i.at40 i.y.runs m)
  let g := fun z => Masks.ind (i.residual k B e z)
  have part := maskFactor mid lastOk i.own a v x y g
  obtain ⟨A,V,X,Y⟩ := i.observed hit
  have ma : midMean a = if B = 28 then midPrice i.first.u.owners i.first.u.x else 1 := by
    unfold a middle
    by_cases h : B = 28
    · simp only [h,true_implies,if_true]
      exact midPriceEq (A h).sub _ (A h).small
    simp only [h,false_implies,Masks.ind,if_true,if_false]
    exact midConst _
  have mv : maskMean v = maskPrice i.last.u.owners i.last.u.x :=
    maskPriceEq V.sub _ V.small
  have mx : maskMean x = maskPrice i.at36 i.x.runs := maskPriceEq X.sub _ X.small
  have my : maskMean y = maskPrice i.at40 i.y.runs := maskPriceEq Y.sub _ Y.small
  rw [ma,mv,mx,my] at part
  unfold probability maskCost
  simp only [mul_assoc]
  refine le_trans ?_ part.le
  apply avgMono
  intro d
  rw [Masks.ind]
  split
  · rename_i test
    change seenTest B i.own (fun r b => i.matched k B r b ∧ snapshot k B i.own i.late r b = e) d at test
    obtain ⟨r',b',⟨h,eq⟩,keep⟩ := test
    obtain ⟨u,v',x',y'⟩ := i.observed h
    have stop : B ≤ 32 := by omega
    have s7 : B = 28 → aligned i.first.u.owners i.first.u.x (compare7 i.own d) :=
      fun he => (u he).align (seven keep he.le)
    have s8 := v'.align (eight keep stop)
    have s9 := x'.align (keep.nine (by omega))
    have s10 := y'.align (keep.ten (by omega))
    have endOk : i.residual k B e (guardColumn i.own d) := ⟨r',b',h,eq,keep.last⟩
    simp only [a,middle,v,x,y,g,Masks.ind,if_pos s7,if_pos s8,if_pos s9,if_pos s10,
      if_pos endOk,one_mul,le_refl]
  have nn (P : Prop) : 0 ≤ Masks.ind P := by unfold Masks.ind; split <;> norm_num
  exact mul_nonneg (nn _) (mul_nonneg (nn _) (mul_nonneg (nn _) (mul_nonneg (nn _) (nn _))))

#print axioms rankBound
end Itinerary
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
