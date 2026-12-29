import Uniform2752MarkedBlock

/-! All six ticket prices and the necessary resolution condition for the
middle dates. Use unrestricted (physical_counts k q) with the scheduled
bound on the permanent limits. -/
set_option autoImplicit false
set_option maxRecDepth 12000

namespace Short2755.Primary.RootGame.Alias29.Reentry.MiddleBand
open Finset Contacts Paths Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section

attribute [local irreducible] Finset.univ

def physical (k : Fin 3) (q : ℕ) : Tests q where
  first r _ := visit k 0 ((Event.path k r).site 0)
  second r _ := visit k 4 ((Event.path k r).site 4)
  center r b _ := boundary k r b
  edge r b _ := block_arrivals k r b
  resolve r b _ := resolution k r b

private theorem fraction {S : Finset Ticket} {d : ℕ} (hd : 0 < d)
    (h : S.card * d ≤ Fintype.card Ticket) :
    (S.card : ℚ) ≤ Fintype.card Ticket * (1 / (d : ℚ)) := by
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity : (0:ℚ) < d)]
  exact_mod_cast h

theorem physical_counts (k : Fin 3) (q : ℕ) : Counts k (physical k q) := by
  have hw : (Event.width k : ℚ) = width k := by simp [Event.width,width]
  constructor
  · intro r l
    rw [← hw]
    exact fraction (Event.limits k).1 (visit_rate k 0 (by decide)
      ((Event.path k r).site 0) (by fin_cases k <;> decide))
  · intro r l
    rw [← hw, ← Nat.cast_ofNat (n := 16), ← Nat.cast_mul]
    exact fraction (Nat.mul_pos (by decide) (Event.limits k).1)
      (visit_rate k 4 (by decide) ((Event.path k r).site 4) (by fin_cases k <;> decide))
  · intro r b l
    simpa only [physical,Nat.cast_ofNat] using fraction (by decide : 0 < 2048) (boundary_rate k r b)
  · intro r b l
    simpa only [physical,Nat.cast_ofNat] using fraction (by decide : 0 < 1024) (block_rate k r b)
  · intro r b l
    simpa only [physical,Nat.cast_ofNat] using fraction (by decide : 0 < 512) (resolution_rate k r b)
  · intro r b l
    rw [div_mul_div_comm,one_mul]
    simpa only [physical,Nat.cast_mul,Nat.cast_ofNat] using
      fraction (by decide : 0 < 2048*512) (overlap_rate k r b)
  · intro a r ha b
    obtain ⟨j,hj,e⟩ := ha.2
    exact necessary_resolution e (mem_Ico.mp hj).1 b

#print axioms physical_counts
end
end Short2755.Primary.RootGame.Alias29.Reentry.MiddleBand
