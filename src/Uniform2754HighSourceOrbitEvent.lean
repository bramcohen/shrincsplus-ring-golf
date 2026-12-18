import Uniform2754HighSourceOrbitIncoming
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Finset Contacts Batch
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000

variable {f : FrameOf} {k : Fin 3} {t : ℕ} (u : Joint.Query) (p : ℕ → ℚ)
    (C : Programs f k t u)

def witnessed (x : Bucket 3) (w : ℚ) :=
  w ≤ 0 ∨ ∃ (a d : ℕ) (e : Weights) (s : Shape) (i : Fin (C a d s e).count) (g : Fin 6),
    a+d ≤ u.total ∧ e ∈ Joint.terms ∧ (s=.full ∨ u.floorAge=0) ∧
    symmetric (C a d s e) ∧ w ≤ p (a+u.extra) * (dated u a d * (C a d s e).w i) ∧
    booked (C a d s e).P ((C a d s e).L i) ((C a d s e).A i) g x

theorem witnessPay (pp : ∀ i,0≤p i) (w : Bucket 3 → ℚ)
    (cover : ∀ x,witnessed u p C x (w x)) : avg w ≤ incoming u p C := by
  rw [←balance]
  apply avgMono
  intro x
  rcases cover x with n|⟨a,d,e,s,i,g,m,he,hs,sym,h,b⟩
  · exact n.trans (floorPay u p C pp x)
  exact h.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (earns (C a d s e) he sym x i g b) (datedNN u a d))
    (pp _)).trans (rowPay u p C pp x a d m e he s hs))

theorem witnessScore (pp : ∀ i,0≤p i) (w : Bucket 3 → ℚ)
    (cover : ∀ x,witnessed u p C x (w x)) (P : Joint.Grid)
    (next : controlled u C P) : avg w ≤ score u p P :=
  (witnessPay u p C pp w cover).trans (calculation u p C P pp next)
#print axioms witnessScore
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
