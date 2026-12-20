import Uniform2754IncompleteWaveStock
import Uniform2754IncompleteCapLink
import Alias29WaveVacancies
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
open _root_.Uniform2754.IncompleteCapLink (ReadAt window_eq)
abbrev capacity28 := _root_.Uniform2754.IncompleteCap.cap

def residue (f : FrameOf) (p : Tapes (Fin n)) (t h : ℕ) (l : ℤ) (w : ℕ) :=
  (Ico l (l+w)).filter fun z => ¬ f.blocked p t h z

theorem residueLe (small : n ≤ 28) (j : Joined p (46-t) t f.site)
    (miss : ¬ Visited p t f.site) (l : ℤ) (w : ℕ) (lo : 0 ≤ l)
    (up : l+w ≤ size h) (read : ReadAt (t+h) w) :
    (residue f p t h l w).card ≤ capacity28 28 (t+h) w := by
  have bounds : 39 ≤ t+h ∧ t+h ≤ 45 ∧ w ≤ 2049 := by
    unfold ReadAt at read
    omega
  rw [capacity28,←window_eq _ _ read]
  refine Wave.vacancies (p:=p) (f:=f) (t:=t) (h:=h) (l:=l)
    (by simpa using small) Wave.valid28 (by omega) (by omega) bounds.2.2 _
    (filter_subset _ _) ?_
  intro x hx
  obtain ⟨sub,out⟩ := mem_filter.mp hx
  obtain ⟨a,b⟩ := mem_Ico.mp sub
  exact (f.frontier p t j miss h (by omega) x (by omega) (by omega)).resolve_left out

theorem residueLast (j : Joined p (46-t) t f.site) (miss : ¬ Visited p t f.site)
    (l : ℤ) (w : ℕ) (lo : 0 ≤ l) (up : l+w ≤ size (46-t)) :
    residue f p t (46-t) l w = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨sub,out⟩ := mem_filter.mp hx
  obtain ⟨a,b⟩ := mem_Ico.mp sub
  exact out (f.completeCover p t j miss x (by omega) (by omega))

#print axioms residueLe
#print axioms residueLast
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
