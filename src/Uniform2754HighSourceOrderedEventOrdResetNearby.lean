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

theorem quiet_gap {a : ℕ} (h : gap k x z a 2) : quiet k x a (a+3) z := by
  intro d hl hu
  have hg := gap_for k x z h (d-a)
  rw [Nat.add_sub_of_le hl] at hg
  exact ⟨gap_miss k x z hg (by omega),gap_off k x z (gap_step k x z hg) (by omega)⟩

def edge (t : ℕ) (y : Ticket) : Prop :=
  ∃ q : ℤ, off (Event.path k y).site (Event.path k x).site t = 1024 + 2049*q ∨
    off (Event.path k y).site (Event.path k x).site t = -1024 + 2049*q

theorem edge_gap {a : ℕ} (h : edge k x a z) (ho : ¬onS k x z (a+1)) :
    gap k x z (a+1) 2 := by
  obtain ⟨q,hq⟩ := h
  obtain ⟨p,hp⟩ := off_succ _ _ _ _ (site_succ k z) (site_succ k x) a
  have hz := toNat_le (Event.turn z a)
  have hx := toNat_le (Event.turn x a)
  have ne : ∀ m : ℤ, off (Event.path k z).site (Event.path k x).site (a+1) ≠ 2049*m :=
    fun _ he => ho (site_eq_of_off _ _ he)
  rcases hq with h|h
  · have hn := ne (2*q+p+1)
    refine ⟨(Event.turn z a).toNat - ((Event.turn x a).toNat : ℤ) - 1,
      2*q+p+1,by omega,?_⟩
    norm_num
    omega
  have hn := ne (2*q+p-1)
  refine ⟨(Event.turn z a).toNat - ((Event.turn x a).toNat : ℤ) + 1,
    2*q+p-1,by omega,?_⟩
  norm_num
  omega

#print axioms edge_gap
#print axioms quiet_gap
end Reset
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
