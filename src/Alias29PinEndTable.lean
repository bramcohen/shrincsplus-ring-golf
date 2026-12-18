import Alias29PinTerminal
import Alias29PinCounts
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Cover Paired Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 17000
variable {H : Type} {a : H → Path} {w : Path} {r : Ranks H}
def slotMenu (d : Fin 8) (n : ℕ) :=
  if n=0 then ({[]} : Finset (List Tile)) else (lastRoutes (8-d.val) n).toFinset
def layouts (n : Fin 8 → ℕ) := Fintype.piFinset fun d => slotMenu d (n d)
def counts (l : Rows H) := fun i => (l i).length
def pattern (l : Rows H) := fun i => (l i).map forget
theorem layoutBound (n : Fin 8 → ℕ) :
    (layouts n).card ≤ ∏ d, if n d=0 then 1 else endCount (n d) := by
  rw [layouts,Fintype.card_piFinset]
  apply prod_le_prod (fun _ _ => Nat.zero_le _)
  intro d _
  rw [slotMenu]
  split
  · simp
  exact (List.toFinset_card_le _).trans (countBound (by omega) (by omega) _)
theorem noEmpty {p : Tapes H} {t h : ℕ} {f : FrameOf} (l : List (Mark H)) (e : half f p t h l) :
    l.length ≠ 0 := by
  have r := Band.spans e 0 le_rfl (by exact _root_.Short2755.Primary.RootGame.Alias29.Geometry.size_pos h)
  obtain ⟨m,u,_⟩ := r
  exact fun k => by simp [List.length_eq_zero_iff.mp k] at u
theorem exactRows.layout {l : Rows H} (e : exactRows a w r l) :
    pattern l ∈ layouts (counts l) ∧
    (∀ i, counts l i=0 ↔ covered w a r (36+i.val)) := by
  constructor
  · apply Fintype.mem_piFinset.mpr
    intro i
    unfold slotMenu counts pattern
    rcases e i with ⟨_,g⟩|⟨_,v⟩
    · simp [g]
    rw [if_neg (noEmpty _ v)]
    exact List.mem_toFinset.mpr (lastList v)
  intro i
  rcases e i with ⟨m,g⟩|⟨m,v⟩
  · simp [counts,g,m]
  simp [counts,m,noEmpty _ v]
#print axioms layoutBound
#print axioms exactRows.layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
