import Uniform2754ChainRepairPopulation
import Uniform2754ChainRepairGrouping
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
section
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
end

def batches (q z B : ℕ) (U : Finset (Fin n)) (v : DrawRanks n) (t : Tape) (c : Roles n) :=
  (Fintype.piFinset (pool B U)).filter fun a => c.Tests q z B v (goal B t) (play ∘ a)

def roleCap (q z n B : ℕ) (C : ℕ → ℚ) :=
  ∀ U : Finset (Fin n),∀ R : Finset (Roles n),
    (∀ c∈R,c.support=U) →
    avg (fun v => avg (fun t => (∑ c∈R,((batches q z B U v t c).card:ℚ)*c.fee q z B)/(2^46:ℚ)^n))
    ≤ C U.card * U.card.factorial

theorem gatherAll {P X V T : Type} [Fintype V] [Fintype T] (D : V → T → Finset (P × X))
    (f : P → Prop) (h : ∀ v t,∀ d∈D v t,f d.1) :
    ∃ R : Finset P,(∀ p∈R,f p) ∧ ∀ v t,∀ d∈D v t,d.1∈R := by
  let _ : DecidableEq P := Classical.typeDecidableEq _
  refine ⟨univ.biUnion fun v => univ.biUnion fun t => (D v t).image Prod.fst,?_,?_⟩
  · intro c j
    obtain ⟨v,_,p⟩ := mem_biUnion.mp j
    obtain ⟨t,_,p⟩ := mem_biUnion.mp p
    obtain ⟨d,m,rfl⟩ := mem_image.mp p
    exact h v t d m
  intro v t d p
  exact mem_biUnion.mpr ⟨v,mem_univ _,mem_biUnion.mpr ⟨t,mem_univ _,mem_image_of_mem _ p⟩⟩

theorem roleTrial {q z : ℕ} {C : ℕ → ℚ} (h : roleCap q z n B C) : trialCap q z n B C := by
  let _ : DecidableEq (Roles n) := Classical.typeDecidableEq _
  intro U D good
  obtain ⟨R,support,mem⟩ := gatherAll D (fun c => c.support=U) (fun v t d m => (good v t d m).1)
  refine le_trans ?_ (h U R support)
  apply avgMono
  intro v
  apply avgMono
  intro t
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine fiberSum R (D v t) (fun c => c.fee q z B) (fun c => c.nonneg _ _ _) (batches q z B U v t) ?_
  intro d p
  have m := good v t d p
  exact ⟨mem v t d p,mem_filter.mpr m.2⟩
theorem roleCeiling {q z : ℕ} {C : ℕ → ℚ} (l : B=28 ∨ B=32) (h : roleCap q z n B C) :
    Plan.repairedCeiling q z n k B C :=
  trialCeiling l (roleTrial h)
#print axioms roleCeiling
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
