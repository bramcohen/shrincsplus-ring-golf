import UnitLabel
namespace Short2755.Primary.Trio.Track.Block
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open scoped Classical
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000
attribute [local instance] records population

theorem reached {A B : Type} [Fintype A] [DecidableEq B] (f : A → B) (v : A) :
    f v ∈ univ.image f := mem_image_of_mem f (mem_univ v)
def roof {A : Type} [Fintype A] (f : A → ℚ) :=
  (insert 0 (univ.image f)).sup' (insert_nonempty _ _) id
theorem roofZero {A : Type} [Fintype A] (f : A → ℚ) : 0 ≤ roof f :=
  le_sup' id (mem_insert_self _ _)
theorem roofAt {A : Type} [Fintype A] (f : A → ℚ) (v : A) : f v ≤ roof f :=
  le_sup' id (mem_insert_of_mem (reached f v))

structure Letter where
  cut : Script
  word : Word
  power : Vec
  active : Prop

variable (x : Phys) (seven : Bool) (t : Fin 14)
def readLetter (z : Path × Word) : Letter :=
  ⟨cutScript t (script x z.1),z.2,grant x z.1 (slotAt t) z.2,active x z.1 (t.val+1)⟩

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
end Short2755.Primary.Trio.Track.Block
