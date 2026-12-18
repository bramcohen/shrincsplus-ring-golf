import Uniform2754ChainRepairPackets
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

theorem encode {q z : ℕ} {U : Finset (Fin n)} {W : Finset (Plan.Key n)}
    {v : DrawRanks n} {r : Draw n}
    (l : B=28 ∨ B=32)
    (good : ∀ e∈W, Plan.realizedRow q z B k U v e ∧ score U e.2.1 r=1)
    (uniq : Set.InjOn (roster B r) (W : Set (Plan.Key n))) :
    ∃ D : Finset (Packet n),(∀ p∈D,p.admissible q z B U v r) ∧
      (∑ e∈W,Plan.ticketFee q z B U e) = ∑ p∈D,p.fee q z B := by
  let _ : DecidableEq (Packet n) := Classical.typeDecidableEq _
  choose f ok eq cost using fun e : ↥W => issue l (good e e.property).1 (good e e.property).2
  have inj : Function.Injective f := by
    intro i j e
    apply Subtype.ext
    exact uniq i.property j.property ((eq i).symm.trans
      ((congrArg (fun p : Packet n => p.projection B U) e).trans (eq j)))
  refine ⟨W.attach.image f,?_,?_⟩
  · intro p h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact ok i
  rw [sum_image inj.injOn,←sum_attach]
  exact sum_congr rfl fun i _ => (cost i).symm

def estimate (q z n B : ℕ) (C : ℕ → ℚ) :=
  ∀ U : Finset (Fin n),∀ W : DrawRanks n → Draw n → Finset (Packet n),
    (∀ v r,∀ p∈W v r,p.admissible q z B U v r) →
    avg (fun v => avg (fun r => ∑ p∈W v r,p.fee q z B)) ≤ C U.card * U.card.factorial

theorem packetCeiling {q z : ℕ} {C : ℕ → ℚ} (l : B=28 ∨ B=32) (h : estimate q z n B C) :
    Plan.repairedCeiling q z n k B C := by
  apply reduces l
  intro U W good uniq
  choose P paid eq using fun v r => encode l (good v r) (uniq v r)
  simp_rw [eq]
  exact h U P paid
#print axioms packetCeiling
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

