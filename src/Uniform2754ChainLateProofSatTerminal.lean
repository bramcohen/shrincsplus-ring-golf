import Uniform2754ChainLateProofSatCatalog
import Uniform2754ChainLateProofSatBill
import Uniform2754ChainOrderedProofNativeJointFourthSheet
import Uniform2754ChainFootprintUniversalLate

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Billing
open Finset Sparse
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Census
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 32000

theorem active {b : ℕ} (lo : 8 ≤ b) (hi : b ≤ 10) (c : Fin 4) :
    32 ≤ (stamp b c).val := by
  rw [stampVal hi c]
  omega

def target (u n : ℕ) (p : Fin 44) : Sheet :=
  if n ≤ 8 then readySheet p (blockAt p) (p.val%4) u n
  else Memo.Joint.target Gather.Universal.Late.fourth (if n < 20 then 4 else 3) n p u

def bills (u n : ℕ) (C : ℕ → Catalog) : ℕ → Page :=
  invoice n (fun b c => target u n (stamp b c)) (fun b => (C b).page)

theorem billsOK (u n : ℕ) (P : Fin 44 → PartialPage) (C : ℕ → Catalog)
    (valid : ∀ b, 8 ≤ b → b ≤ 10 → ∀ j < (C b).size,
      (C b).validAt (combine (fun c => P (stamp b c))) j)
    (checks : ∀ p ∈ activeDates, Checks (P p) (target u n p)) :
    Invoices n (satSheet u n) (bills u n C) := by
  unfold bills
  apply invoiceOK
  · intro b lo hi
    apply Catalog.sound (valid b lo hi)
    apply combineOK
    intro c
    exact checks _ (mem_filter.mpr ⟨mem_univ _, active lo hi c⟩)
  · intro b lo hi c i w
    simp only [satSheet, target]
    split
    · exact le_rfl
    have ag := Port.physical_agrees 28 16 8
    have ok := Gather.Universal.Late.fourth_valid ag (le_refl 28)
    have fit : Gather.Fourth.Matches (Port.physical 28 16 8) 28
        (Gather.Fourth.cells (Ending.sliced 3)) :=
      Gather.Fourth.matches_last (le_refl 28)
        (fun _ _ _ hk i o s => Sparse.lastRateOK ag (le_refl 28) hk i o s)
    exact Memo.Joint.upper ok fit _ _ _ _ (active lo hi c) i w
  · intro b lo hi c i k r
    simp only [satSheet, target]
    split
    · exact le_rfl
    rw [Memo.Joint.pooled]

theorem commonBills (u n : ℕ) (P : Fin 44 → PartialPage) (C : ℕ → Catalog)
    (valid : ∀ b, 8 ≤ b → b ≤ 10 → ∀ j < (C b).size,
      (C b).validAt (combine (fun c => P (stamp b c))) j)
    (checks : ∀ p ∈ activeDates, Checks (P p) (target 16 n p)) :
    Invoices n (satSheet u n) (bills 16 n C) := by
  intro b lo hi
  have eq : satSheet u n b = satSheet 16 n b := by
    funext c
    have h := active lo hi c
    have hb : 8 ≤ (blockAt (stamp b c)).val := by
      change 8 ≤ (stamp b c).val / 4
      omega
    simp only [satSheet]
    split
    · exact Memo.widthEq _ _ _ _ _ _ hb
    exact Memo.Contract.width _ _ _ _ _ _ _ hb
  rw [eq]
  exact billsOK 16 n P C valid checks b lo hi

#print axioms commonBills
#print axioms billsOK
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Billing
