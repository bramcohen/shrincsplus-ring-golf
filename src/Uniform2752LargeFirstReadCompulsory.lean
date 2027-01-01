import Uniform2752LargeFirstReadSlots

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

variable {I P N : Type} {q : ℕ} {p : Tariff} {k : Fin 3} {t : Timeline} {r : Ticket}
    {S : Finset (Fin q)} {c : Change} {x : p.History k t c}
theorem forced_date (i : Fixed c) :
    ∃ s, c = .forced s ∧ i.1 = Cases.block s := by
  obtain ⟨z,j⟩ := i
  have pos := j.isLt
  cases c with
  | normal | free => simp [must,compulsory] at pos
  | forced s =>
    refine ⟨s,rfl,?_⟩
    change z = Cases.block s
    by_contra ne
    simp [must,compulsory,ne] at pos

theorem forced_start (i : Fixed c) (s : ℕ) (hs : s < 44) (hc : c = .forced s) :
    (p.fixedPoint k t r c x i).start = s := by
  subst c
  obtain ⟨s',he,hi⟩ := forced_date i
  cases he
  change 4*i.1.val + ((compulsory (.forced s) i.1).getD 0).val = s
  rw [hi]
  simp only [compulsory,if_true,Option.getD_some]
  change 4*(s/4%11)+s%4 = s
  omega

theorem forced_exists (s : ℕ) (hc : c = .forced s) : Nonempty (Fixed c) := by
  subst c
  exact ⟨Cases.block s,⟨0,by simp [must,compulsory]⟩⟩

#print axioms forced_start
#print axioms forced_exists
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
