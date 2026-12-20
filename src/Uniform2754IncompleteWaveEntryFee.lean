import Uniform2754IncompleteWaveBlockFee
import Uniform2754IncompleteWaveEntry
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
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
open _root_.Uniform2754.IncompleteLaw (Spec spec28 spec32)
open _root_.Uniform2754.IncompleteBlockFold
open _root_.Uniform2754.IncompleteRows (blocks)
open _root_.Uniform2754.IncompleteSeedForm (virt)
open _root_.Uniform2754.BlockFold (Vec)

def waveSpec (B : ℕ) : Spec := if B = 28 then spec28 else spec32
def nextTable (B : ℕ) : Vec Cut ℚ≥0 := if B = 28 then shortFold 32 else seed virt

structure EntryFits (B : ℕ) (I J : Finset (Fin n)) (b : BlockIndex n) (u : Stage n)
    (z : Slip n) (R L O : Finset (Fin n)) : Prop where
  centers : u.centers ⊆ I
  oldest : O ⊆ J
  valid : b.Valid (blocks B) (entryState I.card J.card (u.centers.card,O.card))
    (I \ u.centers) (J \ O)
  fits : b.Fits B u.centers (I \ u.centers) u z R L

variable {ι : Type}

theorem entryFeeLe (B : ℕ) (branch : B = 28 ∨ B = 32)
    (I J : Finset (Fin n)) (small : I.card + J.card ≤ 28)
    (A : Finset ι) (b : ι → BlockIndex n) (u : ι → Stage n) (z : ι → Slip n)
    (R L O : ι → Finset (Fin n)) (p : ι → ℚ≥0)
    (valid : ∀ j ∈ A, EntryFits B I J (b j) (u j) (z j) (R j) (L j) (O j))
    (rest : ∀ C ⊆ A, ∀ w : BlockIndex n, ∀ t f r d o,
      (∀ j ∈ C, b j = w ∧ u j = t ∧ z j = f ∧ R j = r ∧ L j = d ∧ O j = o) →
      ∑ j ∈ C, p j ≤ w.tailFee (blocks B) (nextTable B) d) :
    ∑ j ∈ A, stageFee (blocks B) (waveSpec B) (u j) (z j) (R j) (L j) (p j) ≤
      bill B I.card J.card := by
  have hc : 0 < (waveSpec B).count := by rcases branch with rfl|rfl <;> decide
  have hr : 0 < (waveSpec B).r := by rcases branch with rfl|rfl <;> decide
  have word : (blocks B).word = earlyTable (waveSpec B) := by rcases branch with rfl|rfl <;> rfl
  have groups : (blocks B).groups =
      _root_.Uniform2754.IncompleteSlots.groups capacity28 B 28 29 := by
    rcases branch with rfl|rfl <;> rfl
  have fold : shortFold B = stepBlock (blocks B) (nextTable B) := by
    rcases branch with rfl|rfl <;> rfl
  refine le_trans ?_ (entryLe B I J small (fun K O =>
    let s := entryState I.card J.card (K.card,O.card)
    orders s * shortFold B s) (by intros; exact le_rfl))
  refine byKey A _ (fun j => (u j).centers) _ _
    (fun j hj => mem_powerset.mpr (valid j hj).centers) ?_
  intro K hK C sub same
  refine byKey C _ O _ _ (fun j hj => mem_powerset.mpr (valid j (sub hj)).oldest) ?_
  intro Y hY H sub' same'
  dsimp only
  rw [fold]
  refine blockFeeLe (blocks B) (nextTable B) _ (waveSpec B) hc hr word B groups K
    (I \ K) (J \ Y) rfl (card_sdiff_of_subset (mem_powerset.mp hK))
    (card_sdiff_of_subset (mem_powerset.mp hY)) H b u z R L p ?_ ?_ ?_
  · intro j hj
    have d := (valid j (sub (sub' hj))).valid
    rw [same j (sub' hj),same' j hj] at d
    exact d
  · intro j hj
    have d := (valid j (sub (sub' hj))).fits
    rw [same j (sub' hj)] at d
    exact d
  intro F sf w t f r d key
  refine rest F (Subset.trans sf (Subset.trans sub' sub)) w t f r d Y ?_
  intro j hj
  obtain ⟨a,c,e,g,l⟩ := key j hj
  exact ⟨a,c,e,g,l,same' j (sf hj)⟩

#print axioms entryFeeLe
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
