import Alias29ExternalCap
import RootFundLimit
import RootFundPad
namespace Short2755.Primary.RootGame.Alias29.External.Search
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.CodeW
open scoped Classical
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census _root_.Alias29.Digest Batch RetryBudget
def bare : Mask (Fin 512) := ⟨∅,∅,∅,∅,by simp,by simp,by simp,by simp,Fintype.card_fin _⟩
theorem anyPlace (p : Place) : p ∈ bare.allowed := by
 simp [Mask.allowed,Census.keep,bare]
theorem bare_total : bare.mass = 29*2826625351680 := by
 rw [←bare.sumTickets]
 simp only [Mask.ticket,anyPlace,if_true,_root_.Alias29.raw_total,Fintype.card_fin]
theorem fullPrice : odds bare = Alt131.acc := by
 unfold odds
 rw [bare_total]
 simp only [Ticket,_root_.Alias29.Digest.Route,Ranks,Fintype.card_prod,Fintype.card_fin]
 decide +kernel
variable (u : Key)
variable {S : Type} (update : S → Answer → Option S)
end
end Short2755.Primary.RootGame.Alias29.External.Search
