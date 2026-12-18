import Alias29GridSum
import Alias29SharedPhase
import Alias29CommonWidth
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Paths _root_.Alias29
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option exponentiation.threshold 70000
def billed (u q b : ℕ) (z : Count) :=
  Integer.plus ⟨rarePayment u q b z,0,0⟩ (nearTotal u q b z)
theorem billedEq (u q b : ℕ) (z : Count) :
    Integer.finish (billed u q b z) =
    Integer.fastStep u q b z.k z.x z.y z.z z.tx z.ty z.tz
      (Integer.memo (Integer.uniform u q (10-b))) (Integer.memo (Integer.phase u q (10-b))) := by
  simp only [billed,Integer.plus,zero_add]
  rfl
variable {H : Type} [Fintype H] [DecidableEq H] {g : H → Stage} {b u : ℕ} (o : Overlay b g)
local notation "Q" => Fintype.card H
theorem gridBill (hu : Width u) (hb : b<11) (hq : Q≤28) (hs : VerifiedSize u Q)
    (e : eligible b o.count) (r : ℕ) (hr : r≤65) :
    blockSum u b Q o.count (action Q b o.count) (price u Q (b+1)) r ≤
      dyad (Radix.unpack Integer.B (Integer.finish (billed u Q b o.count)) r) := by
  have high := rareBound o hu hb hq _ r (actionValid Q b o.count)
  obtain ⟨ht,low⟩ := nearBound o hu hb hq hs e r hr
  have he := Integer.fixedTally (rareSize hs hb (soundOverlay o))
  obtain ⟨h1,h2⟩ := Integer.tallyAdd he ht (by decide +kernel)
  refine le_trans ?_ (Integer.tallyFinish (h1.weaken (by decide +kernel)) r hr)
  rw [h2 r hr,Integer.fixedCost,matrixEq o hu hb hq]
  refine le_trans (le_of_eq ?_) (add_le_add high low)
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro c _
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro a _
  unfold nearFee
  split <;> simp
theorem wordBill {q : ℕ} {z : Count} (u : ℕ) (hb : b<11) (h : z.fits) :
    Integer.phase u q (11-b) z.loc = Integer.finish (billed (Integer.firstWidth u b) q b z) := by
  rw [show 11-b=10-b+1 by omega,Integer.phase,show 10-(10-b)=b by omega,
    show 11-(10-b)=b+1 by omega,Integer.fastAt,inspectLoc h]
  simp only [canonEq,billedEq]
  have same : Integer.phase (Integer.firstWidth u (b+1)) q (10-b) =
      Integer.phase (Integer.firstWidth u b) q (10-b) := by
    by_cases h : b=0
    · subst b;rfl
    exact phaseSame _ _ _ _ (by omega)
  rw [same]
  have uni : Integer.uniform (Integer.firstWidth u (b+1)) q (10-b) =
      Integer.uniform (Integer.firstWidth u b) q (10-b) := by
    by_cases h : b=0
    · subst b;rfl
    exact uniformSame _ _ _ _ (by omega)
  rw [uni]
#print axioms gridBill
#print axioms wordBill
end
end Short2755.Primary.RootGame.Alias29.Reentry
