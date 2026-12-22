import Uniform2754CompleteQuiet
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
namespace Coins.Account.CarrierFinite
open Colors Rolling CarrierSupply CarrierAccept PhysicalRanks Wide.Repair.Hybrid
variable {n g q f d : ℕ} {M : Policies} {z : Lanes n} {p : Census} {σ : CarrierAccept.Shape}

open Paths
open _root_.Alias29.CDF (Quad)

def ceilingDigits (j : Fin 11) (D : Finset (Fin 4)) (y : RankDraw j) : Quad :=
  fun a => if a ∈ D then Paths.vec j.val y a else Paths.cap j.val + 1

theorem ceiling_le (j : Fin 11) (D : Finset (Fin 4)) (y : RankDraw j) (a : Fin 4) :
    ceilingDigits j D y a ≤ Paths.cap j.val + 1 := by
  unfold ceilingDigits
  split
  · exact (Paths.bounded j.val y _).trans (Nat.le_succ _)
  exact le_rfl

def eventCode : Event → ℕ
  | .depart | .visit => 2
  | .follow | .send => 1
  | _ => 0

theorem atomTable : ∀ r : Run, r.valid → ∀ a : Fin 4,
    eventCode (r.atSlot a.val) =
      if (r.atom 1).visit = a.val then 2 else
      if Paths.select (r.atom 1) a then 1 else 0 := by
  intro r hr
  cases r with
  | dark => decide +kernel
  | initial j => change j ≤ 4 at hr; interval_cases j <;> decide +kernel
  | send i | visit i => change i < 4 at hr; interval_cases i <;> decide +kernel
  | joins i j =>
    obtain ⟨a,b⟩ : i < j ∧ j ≤ 4 := hr
    interval_cases j <;> interval_cases i <;> decide +kernel

theorem bid_atom (r : Run) (hr : r.valid) (a : Fin 4)
    (x y c : ℕ) (le : y ≤ c) :
    (¬ y < (r.atSlot a.val).bid y x) ↔
      max (if (r.atom 1).visit = a.val then c+1 else 0)
        (if Paths.select (r.atom 1) a then x+1 else 0) ≤ y := by
  have t := atomTable r hr a
  rw [max_le_iff]
  generalize r.atSlot a.val = e at *
  by_cases h : (r.atom 1).visit = a.val <;>
    by_cases k : Paths.select (r.atom 1) a <;>
    cases e <;> simp [h,k,eventCode,Reentry.Event.bid] at t ⊢ <;> omega

theorem quiet_offer (j : Fin 11) (D : Finset (Fin 4)) (y x : RankDraw j)
    {r : Run} (hr : r.valid) (ne : r ≠ .dark) :
    quiet j D r y x ↔ Paths.offerAt j.val (r.atom 1) x ≤ ceilingDigits j D y := by
  constructor
  · intro h a
    unfold ceilingDigits
    split
    next ha => exact (bid_atom r hr a _ _ _ (Paths.bounded j.val y _)).mp (h ne a ha)
    exact Paths.offerBound _ _ _ a
  intro h _ a ha
  have t := h a
  rw [ceilingDigits,if_pos ha] at t
  exact (bid_atom r hr a _ _ _ (Paths.bounded j.val y _)).mpr t

#print axioms quiet_offer

end Coins.Account.CarrierFinite
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
