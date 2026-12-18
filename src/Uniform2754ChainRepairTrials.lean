import Uniform2754ChainRepairPopulation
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
def trialCap (q z n B : ℕ) (C : ℕ → ℚ) :=
  ∀ U : Finset (Fin n),∀ D : DrawRanks n → Tape → Finset (Trial n),
    (∀ v t,∀ d∈D v t,acceptable q z B U v t d) →
    avg (fun v => avg (fun t => (∑ d∈D v t,d.1.fee q z B)/(2^46:ℚ)^n)) ≤ C U.card * U.card.factorial

theorem trialEstimate {q z : ℕ} {C : ℕ → ℚ} (h : trialCap q z n B C) : estimate q z n B C := by
  intro U W good
  choose D mem eq using fun v => drawSum (W v) packTrial (fun p => p.fee q z B)
    (fun d => d.1.fee q z B) trialInj (fun _ _ => rfl)
  simp_rw [eq]
  refine h U D ?_
  intro v t d a
  obtain ⟨x,p,u,rfl⟩ := mem v t d a
  exact acceptable_pack (good v (t,x) p u)

theorem trialCeiling {q z : ℕ} {C : ℕ → ℚ} (l : B=28 ∨ B=32) (h : trialCap q z n B C) :
    Plan.repairedCeiling q z n k B C :=
  packetCeiling l (trialEstimate h)
#print axioms trialCeiling
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

