import Uniform2752MarkedDraw
set_option autoImplicit false
set_option maxRecDepth 12000

namespace Short2755.Primary.RootGame.Alias29.Reentry.MiddleBand
open Finset Contacts Paths Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section

attribute [local irreducible] Finset.univ

def visit (k : Fin 3) (s : ℕ) (a : Site) : Finset Ticket :=
  univ.filter fun x => (Event.path k x).site s = a

theorem visit_spec {k : Fin 3} {s : ℕ} {a : Site} {x : Ticket} (h : x ∈ visit k s a) :
    (Event.path k x).site s = a := by
  simpa only [visit, mem_filter, mem_univ, true_and] using h

theorem visit_rate (k : Fin 3) (s : ℕ) (hs : s ≤ 44) (a : Site)
    {d : ℕ} (h : ceiling (Event.width k*2^s) * d ≤ Event.width k*2^s) :
    (visit k s a).card * d ≤ Fintype.card Ticket := by
  rw [← mul_one d]
  exact ticket_rate k (visit k s a) s 0 hs a a (fun x hx => visit_spec (k := k) (s := s) (a := a) (x := x) hx)
    (fun x hx => visit_spec (k := k) (s := s) (a := a) (x := x) hx) h (by decide)

theorem late_ceiling (k : Fin 3) (s : ℕ) (hs : 7 ≤ s) :
    ceiling (Event.width k*2^s) * 2048 ≤ Event.width k*2^s := by
  rw [Event.width,show (16 : ℕ) = 2^4 by decide,← pow_add,← pow_add]
  exact ceilingPower (show 11 ≤ 4+k.val+s by omega) (by decide)

theorem joint_rate (k : Fin 3) (s t : ℕ) (ht : t ≤ 44) (gap : s+11 ≤ t)
    (a b : Site) {d : ℕ} (h : ceiling (Event.width k*2^s) * d ≤ Event.width k*2^s) :
    (visit k s a ∩ visit k t b).card * (d*2048) ≤ Fintype.card Ticket := by
  refine ticket_rate k (visit k s a ∩ visit k t b) s (t-s) (by omega) a b
    (fun x hx => visit_spec (k := k) (s := s) (a := a) (x := x) (mem_inter.mp hx).1) ?_ h
    (ceilingPower (show 11 ≤ t-s by omega) (by decide))
  intro x hx
  rw [Nat.add_sub_of_le (by omega : s ≤ t)]
  exact visit_spec (k := k) (s := t) (a := b) (x := x) (mem_inter.mp hx).2

theorem early_ceiling (k : Fin 3) :
    ceiling (Event.width k*2^(5-k.val)) * 512 ≤ Event.width k*2^(5-k.val) := by
  fin_cases k <;> decide

#print axioms joint_rate
end
end Short2755.Primary.RootGame.Alias29.Reentry.MiddleBand
