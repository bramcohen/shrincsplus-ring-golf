import Uniform2754IncompleteWaveBitFee
import Uniform2754IncompleteWavePay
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
open _root_.Uniform2754.IncompleteLaw (spec28 spec32 Spec)
open _root_.Uniform2754.IncompleteRows (Roots Row)

namespace Itinerary
variable {k : Fin 3} {B : ℕ} {R : Roots}

theorem maskNN (i : Itinerary n) (B : ℕ) : 0 ≤ i.maskCost B := by
  have h (S : Spec) (A : Finset (Fin n)) (x : Fin n → Choice) :
      0 ≤ ∑ j ∈ range S.count, comparisonPrice S j A x :=
    sum_nonneg fun _ _ => mul_nonneg (by positivity) (prod_nonneg fun _ _ => by positivity)
  unfold maskCost
  refine mul_nonneg ?_ (mul_nonneg (h spec32 _ _) (mul_nonneg (h spec32 _ _) (h spec32 _ _)))
  split
  · exact h spec28 _ _
  exact zero_le_one

def bitAmount (k : Fin 3) (B : ℕ) (i : Itinerary n) (e : Shape n) : ℚ :=
  (1/4) * bits e i.own * probability (i.residual k B e)

theorem amountLe (mid : Matches spec28 midCode) (lastOk : Matches spec32 lastCode)
    (branch : B = 28 ∨ B = 32) (i : Itinerary n) (e : Shape n) (h : occurs k B (i,e)) :
    (offer k B (i,e)).amount i.own ≤
      ((1 / 2^(44-B) : ℚ) * (i.maskCost B * i.weight B)) * bitAmount k B i e := by
  obtain ⟨r,b,m,eq⟩ := h
  have len : e.1.length = 46-B := by
    change snapshot k B i.own i.late r b = e at eq
    rw [←eq]
    exact (readBitsOk ..).1
  have d := i.rankBound mid lastOk branch m e
  have nn : 0 ≤ turnsFee i.own e :=
    mul_nonneg (by positivity) (prod_nonneg fun _ _ => by positivity)
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left d nn)
    (by positivity : 0 ≤ (i.weight B : ℚ))) ?_
  simp only [offer,snapOffer]
  rw [turnsFee,len,show 46-B = (44-B)+2 by omega,pow_add]
  unfold bitAmount
  exact le_of_eq (by ring)

def BitBound (R : Roots) (k : Fin 3) (n B : ℕ) :=
  ∀ (i : Itinerary n) (bs : List Bool) (A : Finset (Shape n)),
    (∀ e ∈ A, occurs k B (i,e) ∧ stem B e = bs) →
    ∑ e ∈ A, bitAmount k B i e ≤ i.bitFee R B

theorem refineBits (mid : Matches spec28 midCode) (lastOk : Matches spec32 lastCode)
    (branch : B = 28 ∨ B = 32) (bound : BitBound R k n B) : Refinements R k n B := by
  intro i bs A h
  let _ : DecidableEq (Shape n) := Classical.typeDecidableEq _
  have eq (p) (hp : p ∈ A) : p = (i,p.2) := Prod.ext (h p hp).2.1 rfl
  have inj : Set.InjOn Prod.snd (↑A : Set (Packet n)) := by
    intro p hp q hq e
    exact Prod.ext ((h p hp).2.1.trans (h q hq).2.1.symm) e
  have d := bound i bs (A.image Prod.snd) (by
    intro e he
    obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    exact ⟨by rw [←eq p hp]; exact (h p hp).1,(h p hp).2.2⟩)
  rw [sum_image inj] at d
  have nn : 0 ≤ (1 / 2^(44-B) : ℚ) * (i.maskCost B * i.weight B) :=
    mul_nonneg (by positivity) (mul_nonneg (maskNN i B) (by positivity))
  rw [priceEq i R branch,←mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left d nn)
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  have w := (h p hp).1
  rw [eq p hp] at w ⊢
  exact amountLe mid lastOk branch i p.2 w

theorem paysBits (A : Row t) (branch : B = 28 ∨ B = 32) (small : n ≤ 28)
    (mono : ∀ r, Monotone (A.roots.up r)) (c : Checks A.roots)
    (ok : Terminal.Rates A.roots) (check : SeedChecks)
    (mid : Matches spec28 midCode) (lastOk : Matches spec32 lastCode)
    (bound : BitBound A.roots k n B) : PaysCut A k n B :=
  paysCut A branch small mono c ok check (refineBits mid lastOk branch bound)

#print axioms paysBits
end Itinerary
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
