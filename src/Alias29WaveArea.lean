import Alias29WaveVacancies
namespace Short2755.Primary.RootGame.Alias29.Contacts.Wave
open Finset _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
variable {H : Type} [Fintype H] {p : Tapes H} {f : FrameOf} {q z t h w : ℕ}
def allot (f : FrameOf) (p : Tapes H) (t h w : ℕ) (a : H) :=
  (Ico (0:ℤ) w).filter fun y =>
    ∃ i < h, ∃ x, f.marker p t i x a ∧ FrameOf.covers i x h y
def missing (f : FrameOf) (p : Tapes H) (t h w : ℕ) :=
  (Ico (0:ℤ) w).filter fun y => ¬f.blocked p t h y
theorem area :
    w ≤ (missing f p t h w).card + ∑ a, (allot f p t h w a).card := by
  have sub : Ico (0:ℤ) w ⊆ missing f p t h w ∪ (univ.biUnion (allot f p t h w)) := by
    intro y hy
    by_cases b : f.blocked p t h y
    · obtain ⟨i,d,x,a,m,c⟩ := b
      exact mem_union_right _ (mem_biUnion.mpr ⟨a,mem_univ _,mem_filter.mpr ⟨hy,i,d,x,m,c⟩⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hy,b⟩)
  simpa using (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
theorem holes (j : Joined p (46-t) t f.site) (v : ¬Visited p t f.site)
    (e : h ≤ 46-t) (l : (w:ℤ) ≤ size h) {y : ℤ} (mem : y ∈ missing f p t h w) :
    f.openSite p t (46-t) h y := by
  obtain ⟨b,c⟩ := mem_filter.mp mem
  obtain ⟨u,k⟩ := mem_Ico.mp b
  exact (FrameOf.frontier f p t j v h e y u (k.trans_le l)).resolve_left c
theorem unpaid (j : Joined p (46-t) t f.site) (v : ¬Visited p t f.site)
    (e : t+h ≤ 46) (pos : 0<t+h) (hw : w ≤ 2049) (l : (w:ℤ) ≤ size h)
    (hq : Fintype.card H ≤ q) (check : valid q z) :
    (missing f p t h w).card ≤ if t+h=46 then 0 else window q z (46-(t+h)) w := by
  have r (y : ℤ) := holes (y:=y) j v (by omega : h ≤ 46-t) l
  split
  · rename_i atEnd
    have a : missing f p t h w = ∅ := by
      apply eq_empty_of_forall_notMem
      intro y hy
      obtain ⟨x,_,m,n⟩ := r y hy
      rw [show 46-t-h=0 by omega,Joined] at m
      exact n m
    simp [a]
  exact vacancies (f:=f) (p:=p) (t:=t) (h:=h) (l:=0) hq check e pos hw _
    (by rw [zero_add];exact filter_subset _ _) r
#print axioms unpaid
end
end Short2755.Primary.RootGame.Alias29.Contacts.Wave
