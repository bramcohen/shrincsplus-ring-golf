import LaneKey
import BlockFactor
namespace Short2755.Primary.Trio.Track.Block
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
attribute [local instance] records population
variable (i : Fin 31) (x : Phys) (seven : Bool) (t : Fin 14)
variable {A : Fin (load i) → Type} [∀ j,Fintype (A j)]
variable (G : ∀ j, A j → Vec) (P : ∀ j, A j → ℚ) (F : ∀ j, A j → Prop)
variable (S : Finset (Item i x)) (e : ∀ j, Path → Word → A j) (b : Fin (load i) → ℚ)
structure LocalCover : Prop where
 priceNN : ∀ j a, 0 ≤ P j a
 rateNN : ∀ j, 0 ≤ b j
 recovers : ∀ j a, a ∈ S → ∀ c, c ∈ S → ∀ w u,
  e j (paths i x a j) w = e j (paths i x c j) u →
    blockKey i x t a j = blockKey i x t c j ∧ w=u
 grants : ∀ j a, a ∈ S → ∀ w,
  G j (e j (paths i x a j) w) = grant x (paths i x a j) (slotAt t) w
 outputs : ∀ j a, a ∈ S → ∀ w,
  F j (e j (paths i x a j) w) ↔ active x (paths i x a j) (t.val+1)
 price : ∀ j a, a ∈ S → ∀ w,
  chunkPrice x (paths i x a j) seven t/255 ≤ b j * P j (e j (paths i x a j) w)
variable (h : LocalCover i x seven t G P F S e b)
include h
end
end Short2755.Primary.Trio.Track.Block
