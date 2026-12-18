import Uniform2754DrawLayout
import Alias29Sampler
namespace Alias29.U2754.Digest
open Finset Short2755.Primary.RootGame.Alias29.Census Short2755.Primary.RateAudit
open ShrincsGolfCandidate.CodeW
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

abbrev Ticket := Route × Ranks
abbrev Carry := (s : Place) → Label (s.2.1,s.2.2.2) → Route → Ranks → Fin 16773 → Fin 98791
def copies := 151*16773
def odds (m : Mask X) : ℚ := m.mass * (copies:ℚ) * Fintype.card Ticket / 2^256

variable (m : Mask X) (t : Carry)
def prize (g : Place → Ticket → ℚ) (s : Place) (c : Choice s) :=
  if s ∈ m.allowed then
    if c.2.2.2.1 = t s c.1 c.2.1 c.2.2.1 c.2.2.2.2 then g s (c.2.1,c.2.2.1) else 0
  else 0
def oneDraw (g : Place → Ticket → ℚ) (x : Answer) : ℚ :=
  if h : good (limbs x) then prize m t g (layout ⟨x,h⟩).1 (layout ⟨x,h⟩).2 else 0

theorem countLive (g : Place → Ticket → ℚ) (s : Place) :
    ∑ c, prize m t g s c = (m.ticket s:ℚ)*copies * ∑ a, g s a := by
  by_cases hs : s ∈ m.allowed
  · have inner (b : Label (s.2.1,s.2.2.2)) (r : Route) (k : Ranks) :
        (∑ z : Fin 98791, ∑ j : Fin 16773, if z = t s b r k j then g s (r,k) else 0) =
          16773 * g s (r,k) := by
      rw [sum_comm]
      simp
    simp only [Choice,Aux,Fintype.sum_prod_type,prize,if_pos hs,inner,sum_const,card_univ,
      nsmul_eq_mul,Fintype.card_fin,Mask.ticket,Ticket,← mul_sum]
    simp only [Label,rawMass,Fintype.card_prod,Fintype.card_fin,copies]
    push_cast
    ring
  · simp [prize,hs,Mask.ticket]

theorem exactDraw (g : Place → Ticket → ℚ) :
    umean Answer (oneDraw m t g) = odds m * m.law.ev (fun s => umean Ticket (g s)) := by
  unfold umean
  rw [← Fintype.sum_subtype_add_sum_subtype (fun x => good (limbs x))]
  have a (x : Accepted) : oneDraw m t g x.val = prize m t g (layout x).1 (layout x).2 := by
    simp [oneDraw,x.property]
  have b (x : {x : Answer // ¬good (limbs x)}) : oneDraw m t g x.val = 0 := by
    simp [oneDraw,x.property]
  simp only [a,b,sum_const_zero,add_zero]
  rw [Equiv.sum_comp layout (fun s => prize m t g s.1 s.2),Fintype.sum_sigma,Finset.sum_div,
    Law.ev,mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [countLive]
  have hm := m.positive
  have ht : (0:ℚ) < Fintype.card Ticket := by exact_mod_cast Fintype.card_pos
  simp only [odds,Answer,Fintype.card_fin,Mask.law,Nat.cast_pow,Nat.cast_ofNat]
  field_simp
  <;> ring
#print axioms exactDraw
end
end Alias29.U2754.Digest
