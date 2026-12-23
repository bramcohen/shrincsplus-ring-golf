import Uniform2754ChainThreeGrid
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 28000
set_option Elab.async false

open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Grant

variable {k : Fin 3} {n : ℕ} {j : Fin 44} {s : Fin 3}

open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix (Role)
open Coins.Account Coins.Account.CarrierPaid Coins.Account.CarrierAlign
open Coins.Account.CarrierEvent Coins.Account.CarrierEncode
namespace Project

open Reentry.Partial.Flex.Wide.Repair.Hybrid
open Reentry.Uniform2754.HighSource
open Coins
open Rolling
open CarrierTapePaid CarrierClose CarrierSupply CarrierRolled CarrierAccept


namespace Opening


open WordCount.Columns
open Coins.Account.Colors

/-- The extra place belongs to the synthetic carrier. -/
def waveAt (i : Fin 25) :=
  if i.val+5=29 then Wave.cap29 else Ordinary2754.cap (i.val+5)

theorem waveAtValid (i : Fin 25) : WaveCap (i.val+4+1) (i.val+5) (waveAt i) := by
  refine ⟨le_rfl,?_⟩
  unfold waveAt
  split
  next eq => rw [eq];exact Wave.valid29
  exact (Ordinary2754.forecast (i.val+5) (by omega) (by omega)).limits

def envelope (s : Fin 3) (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n)
    (k : Fin 3) (u : Fin 64) (p : Atom n) (r : HeadBits j) (lit : Fin (n+1) → Bool)
    (F : Census → ℚ) :=
  scalar n k * foldColumns (WordCount.Columns.allWords j g p.1.val univ.toList)
    (localRows s hj g k u p r lit) (litFor s hj g k u p lit)
    (feeAt s hj g k u p r lit) F

theorem envelopeMono (s : Fin 3) (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n)
    (k : Fin 3) (u : Fin 64) (p : Atom n) (r : HeadBits j) (lit : Fin (n+1) → Bool)
    {F G : Census → ℚ} (cap : ∀ z : Census,z.load ≤ n+1 → F z ≤ G z) :
    envelope s hj g k u p r lit F ≤ envelope s hj g k u p r lit G := by
  have nn : 0 ≤ scalar n k := by unfold scalar;have := Load.capPos k;positivity
  rw [envelope,envelope,←foldColumnsEq,←foldColumnsEq]
  apply mul_le_mul_of_nonneg_left _ nn
  refine sum_le_sum fun x _ => ?_
  rw [allEq,foldEq,foldEq]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (cap _ (loadLe z)) ?_
  let P := (((row j s hj g k u p lit x).trim (alignedStart j)).tighten (alignedStart j))
  have valid : P.valid (alignedStart j) :=
    Pool.tightValid _ (safeCut hj) (Pool.trimValid _ (safeCut hj) (rowValid ..))
  have low : alignedStart j ≤ 36 := (alignedBounds hj).2.1.trans (by decide)
  have good (l) : sound (P.initial (extend r) l) := by
    exact validSound (valid.1.3 () (extend r) l _ (Subset.refl _)) low
  exact Idle.unusedNN (S:=P.seeds (extend r)) (s:=alignedStart j)
    (valid.2 (extend r)).nn good z

def externalSum (s : Fin 3) (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n)
    (k : Fin 3) (p : Atom n) (r : HeadBits j) (F : Census → ℚ) :=
  ∑ a∈choicesAt s hj g k p,envelope s hj g k a.1 p r a.2 F

theorem externalBound (s : Fin 3) (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n)
    (k : Fin 3) (p : Atom n) (r : HeadBits j) (W : Price) (F : Census → ℚ)
    (cap : ∀ z : Census,z.load ≤ n+1 → closing n j W z ≤ F z) :
    gridSum s hj g k p r W ≤ externalSum s hj g k p r F :=
  sum_le_sum fun _ _ => envelopeMono s hj g k _ p r _ cap

#print axioms waveAtValid
#print axioms externalBound

end Opening
end Project
end Grant
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
