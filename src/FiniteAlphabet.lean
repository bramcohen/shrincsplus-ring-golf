import SingleWord
import StageRealization
namespace Short2755.Primary.Trio.Track.Block
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
attribute [local instance] records population

def rowMass {q : ℕ} (t : Fin 14) (d k : ℕ) (α : Alphabet q) : ℚ :=
  letI : ∀ j, Fintype (α.A j) := α.finite
  rankKernel t d α.G α.P α.F k

variable (q : ℕ) (seven : Bool)
abbrev Input (q : ℕ) := Phys × Finset (Fin q) × Finset (Fin q)

def admissible (t : Fin 14) (k r : ℕ) (y : Input q) :=
  ordinaryTarget y.1 seven ∧ Disjoint y.2.1 y.2.2 ∧
  (t.val<2 → y.2.2=∅) ∧ y.2.1.card=k ∧ y.2.2.card=r

def rankAt (t : Fin 14) (k r n d : ℕ) (y : Input q) : ℚ :=
  if admissible q seven t k r y then
    rowMass t d n (finiteAlphabet y.1 seven t y.2.1 y.2.2) else 0

def finiteEdge (s k r n d : ℕ) : ℚ :=
  roof (rankAt q seven (stageAt s) k r n d)

def finiteKernel : Kernel where
  edge := finiteEdge q seven
  pos := fun s k r n d => roofZero (rankAt q seven (stageAt s) k r n d)

theorem finiteReady (x : Phys) (h : ordinaryTarget x seven) :
    realized x seven q (finiteKernel q seven) := by
  intro t I M disj early
  refine ⟨finiteAlphabet x seven t I M,physicalModel x seven t I M early,?_⟩
  intro n d
  change rowMass t d n (finiteAlphabet x seven t I M) ≤ finiteEdge q seven t I.card M.card n d
  rw [finiteEdge,atFin]
  refine le_trans ?_ (roofAt (rankAt q seven t I.card M.card n d) (x,I,M))
  rw [rankAt,if_pos (show admissible q seven t I.card M.card (x,I,M) from ⟨h,disj,early,rfl,rfl⟩)]

variable (i : Fin 31) (x : Phys)
theorem finiteStages (h : ordinaryTarget x seven) (l : Lane) (d : Shifts 14) :
    chargesStage i x seven (finiteKernel (load i) seven) l d :=
  stages _ _ _ _ (finiteReady (load i) seven x h) h l d

theorem finitePays (h : ordinaryTarget x seven) (hi : layer i=0)
    (last : ℕ → Curve) (nn : ∀ n j, 0 ≤ last n j) :
    exactBill i x last ≤ total (load i) seven (finiteKernel (load i) seven) last :=
  realizationPays i x seven _ (finiteReady (load i) seven x h) h hi last nn

#print axioms finiteStages
#print axioms finitePays
end
end Short2755.Primary.Trio.Track.Block
