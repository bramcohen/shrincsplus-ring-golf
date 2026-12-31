import Uniform2754TransportBottomDriverLimitedSafe
import Alias29ColumnStopped
namespace Uniform2754.Compiler
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins execute)
open scoped Classical
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 10000
set_option exponentiation.threshold 10000
set_option backward.isDefEq.respectTransparency false
variable {sz : Sizes} (pg : Programs sz) (h : Hash) (tp : Coins) (sk : SecretKey)
 (adv : Adversary sz) (pk : PublicKey)
def underCap (q : ℕ) : Adversary sz := fun key => restrict (adv key) (min q LIFETIME)
theorem Raw.weaken (t : Raw sz Bool) {l L} (hl : t.Safe l) (le : l ≤ L) : t.Safe L := by
 induction t generalizing l L with
 | done => trivial
 | ask q k ih => exact fun v => ih v (hl v) le
 | sign m k ih =>
   cases l with
   | zero => exact False.elim hl
   | succ l =>
     cases L with
     | zero => omega
     | succ L => exact fun v => ih v (hl v) (by omega)
theorem under_safe (q L : ℕ) (perm : Short2755.Primary.RootGame.Alias29.External.Stopped.permitted q L) :
  (compile pg (underCap adv q) tp pk).Safe L := by
 apply Raw.weaken _ (safe_play pg tp pk (adv pk) (min q LIFETIME) 0 [])
 rcases perm with rfl|⟨rfl,_⟩
 · exact min_le_right _ _
 exact min_le_left _ _
end
end Uniform2754.Compiler
