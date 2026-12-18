import Uniform2754ChainOrderedProofNativeLookup
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 10000

open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered 

variable {n u : ℕ} {b : Fin 11} {g : Fin n → Status}
    {f : Bits 4} {w : Window} {m : Mask} {l : Labeling m (Fin n)}



variable {k : Fin 3} {p : Fin 44} {Y : Pay}



open Census.Packed

namespace Invoice
open Census (Group Tick)


theorem Cert.matrixBill (H : Cert p b) {M : Matrix} (ok : Audited p M) (hi : n≤28)
    (w : Window) :
    Dominates (n:=n) b u w (Census.totalBill k p (Census.grouped b.val true))
      (bill (batch M p n w) (denominator n)) := by
  intro g tr f m l x pos
  obtain ⟨s,t,S,_⟩ := histogram (tally tr x pos) true
  have ht := totals S
  have hc := S.center
  have hx := S.x
  have hy := S.y
  simp only [Single.projectedWindow] at hc hx hy
  have cap : w.x + max (engaged (picked x)).card (stays (picked x)) ≤ n := by omega
  simp only [bill,flagged,batchEq H ok n w _ _ _ cap hi]
  exact H.fastBill (k:=k) g tr f m l x pos

theorem Cert.jobBill (H : Cert p b) {M : Matrix} (ok : Audited p M) (hi : n≤28)
    {r : ℕ} (hw : w.x+w.y+w.z≤r) :
    Dominates (n:=n) b u w (Census.totalBill k p (Census.coarse b.val))
      (bill (job p M n r) (denominator n)) := by
  rw [jobEq H ok]
  exact H.packedBill hi hw

#print axioms Cert.matrixBill
#print axioms Cert.jobBill

end Invoice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending
