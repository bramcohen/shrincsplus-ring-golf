import SiblingModel
import FiniteAlphabet
namespace Short2755.Primary.Trio.Track.Sibling
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
open Block
attribute [local instance] records population
attribute [local irreducible] edge lastBit roll token priceOne echo

variable (x : Phys) (seven : Bool) (t : Fin 14)
def readLetter (z : Path × Word) : Letter :=
  ⟨cutScript t (script x z.1),z.2,send x z.1 (slotAt t) z.2,leaves x z.1 t⟩

def letters := Set.range (readLetter x t)
def letter (v : Path) (w : Word) : ↥(letters x t) :=
  ⟨readLetter x t (v,w),⟨(v,w),rfl⟩⟩

variable {q : ℕ} (I M : Finset (Fin q)) (j : Fin q)
def rawLetter (z : ↥(letters x t)) (p : Path × Word) :=
  if readLetter x t p=z.val ∧ compatible x t I M j p.1 then
    (chunkPrice x p.1 seven t/255) /
      (if j∈M then unitRate x (solo p.1) seven t 0 else 1)
  else 0

def priceLetter (z : ↥(letters x t)) : ℚ :=
  roof (rawLetter x seven t I M j z)

theorem priceEnough (B : Fin q → Path) (w : Word) (early : t.val<2 → M=∅)
    (h : compatible x t I M j (B j)) :
    chunkPrice x (B j) seven t/255 ≤
      factorAt x B seven t M j * priceLetter x seven t I M j (letter x t (B j) w) := by
  rw [mul_comm,←div_le_iff₀ (factorPos x seven t B j M early)]
  apply le_trans _ (roofAt (rawLetter x seven t I M j (letter x t (B j) w)) (B j,w))
  rw [rawLetter]
  split
  · rw [factorAt,unitSingle]
  · rename_i z; exact False.elim (z ⟨rfl,h⟩)

def finiteAlphabet : Alphabet q where
  A := fun _ => ↥(letters x t)
  finite := fun _ => by unfold letters; exact Set.fintypeRange _
  G := fun _ z => z.val.power
  P := priceLetter x seven t I M
  F := fun _ z => z.val.active
  code := fun _ => letter x t
  nn := fun _ _ => roofZero _

theorem physicalModel (early : t.val<2 → M=∅) :
    Models x seven t I M (finiteAlphabet x seven t I M) := by
  constructor
  · intro j v u _ _ w y h
    change letter x t v w=letter x t u y at h
    have eq := congrArg Subtype.val h
    exact ⟨congrArg Letter.cut eq,congrArg Letter.word eq⟩
  · intro j v _ w
    rfl
  · intro j v _ w
    rfl
  · intro B j h w
    dsimp only [finiteAlphabet]
    exact priceEnough x seven t I M j B w early h


#print axioms physicalModel
end
end Short2755.Primary.Trio.Track.Sibling
