import Uniform2754ChainRepairLedger
import Uniform2754ChainRepairUniform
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


namespace Coins

open Paired
theorem nearEnd {T K : Finset (Fin n)} {v : DrawRanks n} {t : Tape} {E : ℕ → ℕ → ℚ}
    (le : K⊆T) (e : correct n E) :
    finalRate 36 T v t (pool 36 T) K ≤ (2^46:ℚ)^n * E K.card (T.card-K.card) := by
  have b := card_le_card le
  have c : T.card≤n := by simpa using card_le_univ T
  obtain ⟨m,p⟩ := e K.card (T.card-K.card) (by omega)
  have eq : (∏ _ : Fin n,(2^46:ℚ))=(2^46:ℚ)^n := by simp
  rw [←eq]
  refine paidUsing (by decide) le (fun _ => 2^46) (by intros;positivity)
    (fun _ h => offPool h (Subset.refl _)) m p ?_
  intro i
  have u : orient T K i=.pending ∨ orient T K i=.centered := by unfold orient;split <;> simp
  have q : i.val∈K ↔ (orient T K i).live=true := by
    unfold orient
    split <;> simp_all [Status.live]
  refine ⟨_,uniformInput u (fun _ h => (mem_filter.mp h).2.trans q),?_⟩
  unfold crude
  cases (orient T K i).live <;> simp
#print axioms nearEnd
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

