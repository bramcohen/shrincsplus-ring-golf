import Alias29PinQuiet
import Alias29WaveGaps
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Wave Paired Finset _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
variable {H : Type} [Fintype H] [DecidableEq H] {a : H → Path} {w : Path} {s q z : ℕ} {r : Ranks H}
def outerDepth (d : Fin 4) := min 7 (8-d.val)
def witnesses (a : H → Path) (w : Path) (s q z : ℕ) (d : Fin 4) (S : Finset H) :=
  let i := s+d.val
  let J := outerDepth d
  let f := frame w i
  Wave.Selection (Wave.score f (paths a) (i+1) J) (threshold q z (i+1) J) S ∧
    ∀ j ∈ S, outerAt (a j) w s d.val
theorem needOuter (d : Fin 4) (hs : s+4 ≤ 36) (hq : Fintype.card H ≤ q) (v : Wave.valid q z)
    (e : Joined (paths a) (45-(s+d.val)) (s+d.val+1) (Sibling w (s+d.val)) ∨ covered w a r (s+d.val)) :
    ∃ S, (covered w a r (s+d.val) ∧ S=∅) ∨
      (¬covered w a r (s+d.val) ∧ witnesses a w s q z d S) := by
  by_cases x : covered w a r (s+d.val)
  · exact ⟨∅,Or.inl ⟨x,rfl⟩⟩
  have j := e.resolve_right x
  rw [show 45-(s+d.val)=46-(s+d.val+1) by omega] at j
  obtain ⟨S,p,g⟩ := Wave.outer (f:=frame w (s+d.val)) j (fun h => x (Or.inl h))
    (by omega) hq v (outerDepth d)
  refine ⟨S,Or.inr ⟨x,p,?_⟩⟩
  intro k hk
  obtain ⟨i,l,y,m,_,_,u⟩ := g k hk
  have b := size_pos i
  unfold outerDepth at l
  exact ⟨i,by omega,by omega,y,by omega,m⟩
theorem needWord (hs : s+4 ≤ 36) (hq : Fintype.card H ≤ q) (v : Wave.valid q z)
    (e : ∀ d : Fin 4, Joined (paths a) (45-(s+d.val)) (s+d.val+1) (Sibling w (s+d.val)) ∨
      covered w a r (s+d.val)) :
    ∃ S : Fin 4 → Finset H,
      (∀ d, (covered w a r (s+d.val) ∧ S d=∅) ∨
        (¬covered w a r (s+d.val) ∧ witnesses a w s q z d (S d))) ∧
      (∀ d, ∀ j ∈ S d, Models (a j) w s .dark) ∧
      (∀ d c, d ≠ c → Disjoint (S d) (S c)) := by
  choose S h using fun d => needOuter d hs hq v (e d)
  have m (d) (j) (l : j ∈ S d) : outerAt (a j) w s d.val := by
    rcases h d with ⟨_,u⟩|⟨_,_,u⟩
    · simp [u] at l
    exact u j l
  refine ⟨S,h,fun d j l => outside (m d j l) d.isLt,?_⟩
  intro d c ne
  apply disjoint_left.mpr
  intro j u b
  rcases lt_or_gt_of_ne (show d.val ≠ c.val from fun l => ne (Fin.ext l)) with t|t
  · exact separate (m d j u) (m c j b) t
  exact separate (m c j b) (m d j u) t
#print axioms needWord
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
