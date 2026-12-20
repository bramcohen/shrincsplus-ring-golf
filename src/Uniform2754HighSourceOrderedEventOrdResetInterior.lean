import Uniform2754HighSourceOrderedEventOrdResetLog

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

namespace Reset
variable (k : Fin 3) (x : Ticket) (H : Ticket → Prop) (z : Ticket)

open DepartedGeo

/-- The pin is separated from the target, excluding the two parents
that already share an outgoing child with it. -/
def interior (t : ℕ) (y : Ticket) : Prop :=
  ∃ e q : ℤ, off (Event.path k y).site (Event.path k x).site t = e + 2049*q ∧
    ((897 ≤ e ∧ e ≤ 1023) ∨ (-1023 ≤ e ∧ e ≤ -897))

theorem interior_gap {a : ℕ} (h : interior k x a z) :
    gap k x z a 10 ∧ gap k x z (a+1) 9 := by
  obtain ⟨e,q,he,hb⟩ := h
  obtain ⟨p,hp⟩ := off_succ _ _ _ _ (site_succ k z) (site_succ k x) a
  have hz := toNat_le (Event.turn z a)
  have hx := toNat_le (Event.turn x a)
  rw [he] at hp
  refine ⟨⟨e,q,he,by norm_num; omega⟩,?_⟩
  rcases hb with h|h
  · refine ⟨2*e + (Event.turn z a).toNat - (Event.turn x a).toNat - 2049,
      2*q+p+1,by omega,?_⟩
    norm_num
    omega
  refine ⟨2*e + (Event.turn z a).toNat - (Event.turn x a).toNat + 2049,
    2*q+p-1,by omega,?_⟩
  norm_num
  omega

theorem interior_quiet {a : ℕ} (h : interior k x a z) :
    quiet k x a (a+3) z := by
  obtain ⟨h0,h1⟩ := interior_gap k x z h
  have h2 := gap_step k x z h1
  have h3 := gap_step k x z h2
  intro d hl hu
  have he : d = a ∨ d = a+1 ∨ d = a+2 := by omega
  rcases he with rfl|rfl|rfl
  · exact ⟨gap_miss k x z h0 le_rfl,gap_off k x z h1 (by decide)⟩
  · exact ⟨gap_miss k x z h1 (by decide),gap_off k x z h2 (by decide)⟩
  exact ⟨gap_miss k x z h2 le_rfl,gap_off k x z h3 le_rfl⟩

#print axioms interior_quiet
end Reset
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
