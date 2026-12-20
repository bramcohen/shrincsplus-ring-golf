import Uniform2754IncompleteTerminalLedgerAvg
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace Terminal
open _root_.Uniform2754.IncompleteRows (Roots)
variable {R : Roots} {a B : ℕ} {S U : Finset (Fin n)} {bs : List Bool} {rho : ℕ → ℚ≥0}

theorem averageSum (ok : Rates R) (ha : a ≤ 8) (cost : Enough rho)
    (branch : B = 36 ∨ B = 40) (small : n ≤ 28)
    (hr : U.Nonempty → 2 ≤ U.card ∧ U.card ≤ 28)
    (A : Finset (Ledger n)) (valid : ∀ c ∈ A, c.Valid B bs S U ∧ c.GuardOK B S)
    (F : MaskRow S → MaskRow S → EndRow S → ℚ)
    (cover : ∀ m l z, F m l z ≤ ∑ c ∈ A, c.charge (rates R a U.card 0) B bs S U m l z) :
    maskMean (fun m => maskMean (fun l => avg (F m l))) ≤
      tailBill (endAtCut B rho (rates R a U.card 0)) ∅ S U := by
  let p := rates R a U.card 0
  refine le_trans (maskMono fun m => maskMono fun l => avgMono (cover m l)) ?_
  refine le_trans ?_ (ledgerSum ok ha cost branch small hr A (fun c hc => (valid c hc).1))
  have inner (m : MaskRow S) :
      maskMean (fun l => avg (fun z => ∑ c ∈ A, c.charge p B bs S U m l z)) =
        ∑ c ∈ A, maskMean (fun l => avg (c.charge p B bs S U m l)) := by
    simp only [avgOver]
    exact maskSeries A (fun c l => avg (c.charge p B bs S U m l))
  change maskMean (fun m => maskMean (fun l => avg (fun z => ∑ c ∈ A, c.charge p B bs S U m l z))) ≤ _
  rw [funext inner]
  rw [maskSeries A (fun c m => maskMean (fun l => avg (c.charge p B bs S U m l)))]
  apply sum_le_sum
  intro c hc
  exact Ledger.averageLe ok ha branch hr (valid c hc).1 (valid c hc).2

#print axioms averageSum
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
