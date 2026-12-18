import Alias29PinWideList
import Alias29PinWideEnroll
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 10000
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}



variable {a : H → Path} {s q z : ℕ} {c : H → Column} {y : Column}
theorem original (i : ℕ) (l : i < 44) :
    covered (completePath w y) (fun j => completePath (a j) (c j)) R i ↔ covered w a R i := by
  have h (p : Path) (b : Column) : (completePath p b).dir i=p.dir i := if_pos l
  simp only [covered,Direct,Visited,GoodSend,paths,Sibling,h,unchangedSite _ _ l.le,
    unchangedSite _ _ (show i+1 ≤ 44 by omega)]
theorem Ticket.original (t : Ticket) (a w : Path) (x y : Column) (l : s+4 ≤ 36) :
    t.keeps s (completePath a x) (completePath w y) ↔ t.keeps s a w := by
  have v := t.small
  simp only [keeps,inGroup,extFrame w y (by omega : s+t.d.val < 44),
    unchangedSite a x (by omega : s+t.d.val+1+t.j ≤ 44)]
theorem originalDark (a w : Path) (x y : Column) (l : s+4 ≤ 36)
    (e : Models (completePath a x) (completePath w y) s .dark) : Models a w s .dark := by
  refine ⟨trivial,?_⟩
  intro i hi
  have h (p : Path) (b : Column) : (completePath p b).dir (s+i)=p.dir (s+i) := if_pos (by omega)
  simpa only [slot,event,h,unchangedSite _ _ (show s+i ≤ 44 by omega)] using e.2 i hi
theorem busyEq (a : H → Path) (w : Path) (x : H → Column) (y : Column) (l : s+4 ≤ 36) :
    busy (fun j => completePath (a j) (x j)) (completePath w y) s = busy a w s := by
  ext j
  simp only [busy,mem_filter,mem_univ,true_and]
  apply not_congr
  refine ⟨originalDark _ _ _ _ l,?_⟩
  intro m
  refine ⟨trivial,?_⟩
  intro i hi
  have h (p : Path) (b : Column) : (completePath p b).dir (s+i)=p.dir (s+i) := if_pos (by omega)
  simpa only [slot,event,h,unchangedSite _ _ (show s+i ≤ 44 by omega)] using m.2 i hi
theorem roster (hs : s+4 ≤ 36) (hq : Fintype.card H ≤ q) (v : Wave.valid q z)
    (e : ∀ d : Fin 4, Joined (paths a) (45-(s+d.val)) (s+d.val+1) (Sibling w (s+d.val)) ∨
      covered w a R (s+d.val)) :
    ∃ o,Roster s q z (deficit a w R s) (busy a w s) o ∧ meets a w s o :=
  gather hs hq v e [0,1,2,3] (by decide) _ (Subset.refl _) (fun _ _ _ h =>
    Or.inl (mem_filter.mp h).2)
theorem actual (hs : s+4 ≤ 36) (hq : Fintype.card H ≤ q) (v : Wave.valid q z)
    {b : Fin 11} {d : Fin 4} (hb : 4*(b.val+1) ≤ s) (e : beyond b d w a R c y) :
    ∃ o,Roster s q z (deficit a w R s) (busy a w s) o ∧ meets a w s o := by
  obtain ⟨o,f,h⟩ := roster (a:=fun j => completePath (a j) (c j)) (w:=completePath w y)
    (R:=R) hs hq v (fun i => e.2.2.2.1 _ (by omega) (by omega))
  have eq : (fun i : Fin 4 => ¬covered (completePath w y)
      (fun j => completePath (a j) (c j)) R (s+i.val)) = deficit a w R s :=
    funext fun i => propext (not_congr (original _ (by omega)))
  unfold deficit at f
  rw [eq,busyEq a w c y hs] at f
  exact ⟨o,f,fun k t ht => ⟨originalDark _ _ _ _ hs (h k t ht).1,
    (t.original _ _ _ _ hs).mp (h k t ht).2⟩⟩
#print axioms actual
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide
