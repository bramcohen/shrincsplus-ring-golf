import Uniform2754ChainRepairPhysicalClear
import Uniform2754ChainRepairPhysicalFlow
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

namespace Coins.Account
open Paired
variable {K T : Finset (Fin n)} {v : DrawRanks n} {S : Fin n → Finset Seed} {t : Tape}

theorem whole (h : B≤44) {c : Fin n → Account} {E : ℕ → ℕ → ℚ} (r : Fin n → List Act)
    (m : table8 K.card (T.card-K.card) ≤ E K.card (T.card-K.card))
    (pos : 0≤E K.card (T.card-K.card))
    (initial : ∀ i,ready (goal B t) s (S i) (c i))
    (plans : ∀ i,program s (c i) (r i))
    (real : ∀ i,∀ a∈S i,reads (play a) (goal B t) s (r i))
    (key : ∀ i,i∈K ↔ (process s (c i) (r i)).hot=true)
    (small : ∀ i∉T,process s (c i) (r i)=.ordinary .fresh → ((S i).card:ℚ)≤2^46) :
    avg (fun R => renewCount B S T K (switchRanks T v R) t) ≤
      endPayment T K (fun i => process s (c i) (r i)) E :=
  clear h m pos (fun i => execute (initial i) (plans i) (real i)) key small

#print axioms whole
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

