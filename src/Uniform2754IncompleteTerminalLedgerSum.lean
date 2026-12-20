import Uniform2754IncompleteTerminalLedger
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
open _root_.Uniform2754.IncompleteEndFold (wordKernel payKernel)
open _root_.Uniform2754.BlockFold (foldVal)
variable {R : Roots} {a B : ℕ} {rho : ℕ → ℚ≥0} {bs : List Bool} {S U : Finset (Fin n)}

theorem ledgerSum (ok : Rates R) (ha : a ≤ 8) (cost : Enough rho)
    (branch : B = 36 ∨ B = 40) (small : n ≤ 28)
    (hr : U.Nonempty → 2 ≤ U.card ∧ U.card ≤ 28)
    (A : Finset (Ledger n)) (valid : ∀ c ∈ A, c.Valid B bs S U) :
    let p := rates R a U.card 0
    ∑ c ∈ A, c.total p B S U ≤ tailBill (endAtCut B rho p) ∅ S U := by
  intro p
  rcases branch with rfl | rfl
  · have k (c) (h : c ∈ A) := ((valid c h).one rfl).2.2
    have one (c) (h : c ∈ A) := ((valid c h).one rfl).1
    have two (c) (h : c ∈ A) : c.last.valid 36 bs 40 false (c.first.next ∅)
        (c.first.remaining S) U := by
      rw [←k c h]
      exact (valid c h).two
    have inj (c) (hc : c ∈ A) (d) (hd : d ∈ A)
        (f : c.first.agrees d.first) (l : c.last.agrees d.last) : c = d := by
      have eq := Entry.cleanEq ((valid c hc).one rfl).2.1 ((valid d hd).one rfl).2.1
        f (one c hc).state (one d hd).state
      exact Ledger.unique (valid c hc) (valid d hd) (by rw [k c hc,k d hd,eq]) eq l
    refine le_trans ?_ (chainBill36 ok ha cost bs S U small hr A Ledger.first Ledger.last
      (seedAt p 36) one two inj)
    apply sum_le_sum
    intro c hc
    simp only [Ledger.total,if_true,k c hc,Ledger.left]
    exact le_rfl
  have one (c) (h : c ∈ A) := ((valid c h).pay rfl).2
  have two (c) (h : c ∈ A) : c.last.valid 40 bs 40 false c.centers (S \ c.centers) U :=
    (valid c h).two
  exact chainBill40 ok ha cost bs S U small hr A Ledger.centers Ledger.last (seedAt p 40)
    one two (fun c hc d hd eq => Ledger.unique (valid c hc) (valid d hd) eq
      (((valid c hc).pay rfl).1.trans ((valid d hd).pay rfl).1.symm))

#print axioms ledgerSum
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
