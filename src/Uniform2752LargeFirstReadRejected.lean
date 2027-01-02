import Uniform2752LargeFirstTrialBudget
import Uniform2752LargeFirstTrialSites

/-! A failed flag or missed-date test can give equality of two zero
history costs. It cannot supply even one joint record. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh UnionLaw BoundaryFrame Contacts.Sieve.Large
open Uniform2752InteriorBandTariff
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000


variable {q h : ℕ} {L Y : Type} [Fintype L] [Fintype Y]
    (P : Plan q) (p : Tariff) (k : Fin 3) (j : ℕ) (t : Timeline)
    (S : Finset (Fin q)) (K : Consts) (T : ℕ → Terms) (δ : Fin h → Shift)
    (D : Finset (List Arc)) (r : Ticket) (M : Fin 11 → Miss)
    (names : Draws k q → L → Finset Y) (live : Draws k q → L → Prop)
    (keep : L → (xs : List Arc) → Fin xs.length → Fin q → Prop)

def passing :=
  ∀ z : Fin 11, Slots.pass j z (M z) (t.state z.castSucc) (t.state z.succ)

theorem rejected (d : ℕ) (β share front : ℚ) (c : Change) (x : p.History k t c)
    (bad : ¬ passing j t M) :
    priced P k j t S K T δ D r M names live keep d β share
      (front * ((p.terminalRate t : ℚ) / 2048)^h * (∏ z, p.netPrice k t c j z (M z)) *
        ∏ a, (1 / (p.volume k t r c x a : ℚ))) := by
  refine ⟨fun _ _ _ => 0,?_,?_⟩
  · intro xs _ _ m _ a _
    have empty : jointRecords P k j t S δ r M names live keep xs m a = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro ⟨row,f,e⟩ hr
      exact bad (sites_of_record P k j t S δ r M names live keep xs m a row f e hr).2.2.2.2.1
    simp [empty]
  · unfold passing at bad
    obtain ⟨z,no⟩ := not_forall.mp bad
    have zero : p.netPrice k t c j z (M z) = 0 := by
      simp [netPrice,Slots.toll,no]
    have empty : (∏ i, p.netPrice k t c j i (M i)) = 0 :=
      prod_eq_zero (mem_univ z) zero
    simp [empty,taggedPrice]

#print axioms rejected
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
