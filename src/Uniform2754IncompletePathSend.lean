import Uniform2754IncompletePathPast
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
namespace PathBill
open Paths
variable {k : Fin 3} {i : ℕ} {P : Sample n → Prop}

def compareAt (i : ℕ) (j : Fin n) (u : DrawRanks n) :=
  Paths.ordinary (splitRanks u.1).1 i ≤ Paths.ordinary (splitRanks (u.2 j)).1 i

def aligned (k : Fin 3) (i : ℕ) (j : Fin n) (z : Sample n) :=
  Sibling (Event.path k (z.1 j)) i = Sibling (Event.path k z.2) i

theorem compareLate (fresh : used t ≤ i/4) (j : Fin n) :
    futureOnly (used t) (compareAt i j) := by
  have eq (u v : Rank) (g : sameLate (used t) u v) :
      Paths.ordinary (splitRanks u).1 i = Paths.ordinary (splitRanks v).1 i := by
    unfold Paths.ordinary
    split
    next a => rw [g.2 ⟨i/4,a⟩ fresh]
    rfl
  intro u v x y
  rw [compareAt,compareAt,eq _ _ x,eq _ _ (y j)]

theorem Past.separate (m : Past k t P) (fresh : used t ≤ i/4) (j : Fin n) :
    probability (fun z => (P z ∧ aligned k i j z) ∧ Event.digits z.2 i ≤ Event.digits (z.1 j) i) =
      probability (fun z => P z ∧ aligned k i j z) * probability (compareAt i j) := by
  apply splitStable (fun z => P z ∧ aligned k i j z) _ (compareLate fresh j)
  intro x y b c tx tb ux ub
  have eq : P (b,x) ↔ P (c,y) :=
    ⟨m.ranks x y b c tx tb ux ub,m.ranks y x c b tx.symm (fun j => (tb j).symm)
      (fun l h => (ux l h).symm) (fun j l h => (ub j l h).symm)⟩
  simp only [aligned,eq,samePath k tx,samePath k (tb j)]

#print axioms Past.separate
end PathBill
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
