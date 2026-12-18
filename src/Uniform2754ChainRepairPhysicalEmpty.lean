import Uniform2754ChainRepairPhysicalThreshold
import Uniform2754ChainRepairPhysicalBill
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Forest.Physical
open Return.OrbitBill

def excluded (k : Fin 3) (n j : ℕ) (m : Fin 9) : Prop :=
  (if m.val<8 then m.val+3 else n+2) ≤ 2^(Return.floor k j)

theorem empty {j : ℕ} {m : Fin 9} (c : excluded k n j m) :
    piece k n j m = 0 := by
  have no (b : Bucket n) (x : Ticket) :
      ¬completeClass j (span j) (span_le j) m k n b x := by
    intro e
    have count := counted k n j _ (span_le j) x b m e
    rw [selected,dif_pos e.1] at count
    obtain ⟨w,_,_⟩ := (physicalShapes k n j _ x b e.1 (span_le j)).choose_spec
    have lower := threshold (y:=x) (j:=j) (k:=k) (b:=b) w
    have upper := atMostLoad w (span_le j)
    unfold excluded at c
    split at c
    next hm => exact (not_le_of_gt lower) ((count.2.1 hm).le.trans c)
    exact (not_le_of_gt lower) (upper.trans c)
  simp [piece,occurrenceCost,Masks.ind,no,avgConst]

theorem noCharge {j : ℕ} {m : Fin 9} (hi : j<44) (c : excluded k n j m) :
    tested k n j hi m 0 :=
  .inr (empty c).le

#print axioms noCharge
end Forest.Physical
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

