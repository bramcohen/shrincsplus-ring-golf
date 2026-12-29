import Uniform2752InteriorBandTraces
import Uniform2752InteriorBandPartition

/-! Extract a mark from the selected band, using only the first
nine transitions of a trace. Later transitions need no exit test. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
open Finset InteriorFoldRecur
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {X : Type} {k : Fin 3} {plan : Plan} {q : ℕ} {c : Case}
  {key : PathKey} {exits : Fin 9 → ℕ} {n : ℕ}

def lowerLimit (plan : Plan) (k : Fin 3) (q : ℕ) (c : Case) :=
  prev q (plan k q c.1 c.2.2) c.2.1

theorem PathKey.selected_exits (h : key.Matches plan k q c)
    (eq : key.exits = adjusted k exits) :
    (lowerLimit plan k q c = 0 ∨ ∃ b, lowerLimit plan k q c + extra k b < exits b) ∧
      ∀ b, exits b ≤ c.2.1 + extra k b := by
  unfold lowerLimit
  rw [h.1,h.2.1]
  exact inBand_iff_blocks.mp (eq ▸ h.2.2)

def Program.exitMarks (p : Program X) (u : Program.Trace X n) (hn : 9 ≤ n)
    (plan : Plan) (k : Fin 3) (q : ℕ) (c : Case) (exits : Fin 9 → ℕ) :=
  ∀ b : Fin 9, lowerLimit plan k q c = 0 ∨ lowerLimit plan k q c + extra k b < exits b →
    p.mark b.val (vert u.1 u.2 (b.castLE hn).castSucc) (u.2 (b.castLE hn))

theorem Program.exitMarks.markedPath {p : Program X} {u : Program.Trace X n}
    {hn : 9 ≤ n} (marks : p.exitMarks u hn plan k q c exits)
    (h : key.Matches plan k q c) (eq : key.exits = adjusted k exits) :
    marked p.mark 0 u.1 u.2 := by
  have witness : ∃ b : Fin 9, lowerLimit plan k q c = 0 ∨ lowerLimit plan k q c + extra k b < exits b := by
    rcases (PathKey.selected_exits h eq).1 with zero | ⟨b,hb⟩
    · exact ⟨0,.inl zero⟩
    exact ⟨b,.inr hb⟩
  obtain ⟨b,hb⟩ := witness
  exact ⟨b.castLE hn,by rw [Nat.zero_add]; exact marks b hb⟩

#print axioms Program.exitMarks.markedPath
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
