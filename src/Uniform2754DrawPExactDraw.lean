import Uniform2754DrawPLayout
import Alias29Sampler
namespace Alias29.U2754.DigestP
open Finset Short2755.Primary.RootGame.Alias29.Census Short2755.Primary.RateAudit
open ShrincsGolfCandidate.CodeW
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

abbrev Ticket := Route × Ranks
abbrev Carry (P : Point) := (s : Place) → MapP.Label P.h (s.2.1,s.2.2.2) → Route → Ranks → Fin 16773 → Fin P.T
def copies (P : Point) := P.h*16773
def odds (P : Point) (m : Mask X) : ℚ := m.mass * (copies P:ℚ) * Fintype.card Ticket / 2^256

variable (P : Point) (m : Mask X) (t : Carry P)
def prize (g : Place → Ticket → ℚ) (s : Place) (c : Choice P s) :=
  if s ∈ m.allowed then
    if c.2.2.2.1 = t s c.1 c.2.1 c.2.2.1 c.2.2.2.2 then g s (c.2.1,c.2.2.1) else 0
  else 0
def oneDraw (g : Place → Ticket → ℚ) (x : Answer) : ℚ :=
  if h : good P (limbs x) then prize P m t g (layout P ⟨x,h⟩).1 (layout P ⟨x,h⟩).2 else 0

theorem countLive (g : Place → Ticket → ℚ) (s : Place) :
    ∑ c, prize P m t g s c = (m.ticket s:ℚ)*copies P * ∑ a, g s a := by
  by_cases hs : s ∈ m.allowed
  · have inner (b : MapP.Label P.h (s.2.1,s.2.2.2)) (r : Route) (k : Ranks) :
        (∑ z : Fin P.T, ∑ j : Fin 16773, if z = t s b r k j then g s (r,k) else 0) =
          16773 * g s (r,k) := by
      rw [sum_comm]
      simp
    simp only [Choice,Aux,Fintype.sum_prod_type,prize,if_pos hs,inner,sum_const,card_univ,
      nsmul_eq_mul,Fintype.card_fin,Mask.ticket,Ticket,← mul_sum]
    simp only [MapP.Label,rawMass,Fintype.card_prod,Fintype.card_fin,copies]
    push_cast
    ring
  · simp [prize,hs,Mask.ticket]

theorem exactDraw (g : Place → Ticket → ℚ) :
    umean Answer (oneDraw P m t g) = odds P m * m.law.ev (fun s => umean Ticket (g s)) := by
  unfold umean
  rw [← Fintype.sum_subtype_add_sum_subtype (fun x => good P (limbs x))]
  have a (x : Accepted P) : oneDraw P m t g x.val = prize P m t g (layout P x).1 (layout P x).2 := by
    simp [oneDraw,x.property]
  have b (x : {x : Answer // ¬good P (limbs x)}) : oneDraw P m t g x.val = 0 := by
    simp [oneDraw,x.property]
  simp only [a,b,sum_const_zero,add_zero]
  rw [Equiv.sum_comp (layout P) (fun s => prize P m t g s.1 s.2),Fintype.sum_sigma,Finset.sum_div,
    Law.ev,mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [countLive]
  have hm := m.positive
  have ht : (0:ℚ) < Fintype.card Ticket := by exact_mod_cast Fintype.card_pos
  simp only [odds,Answer,Fintype.card_fin,Mask.law,Nat.cast_pow,Nat.cast_ofNat,copies]
  field_simp
  <;> ring
#print axioms exactDraw
end
end Alias29.U2754.DigestP
