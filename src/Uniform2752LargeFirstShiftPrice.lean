import Uniform2752LargeFirstPaidSplit
import Uniform2752LargeFirstDirect
import Uniform2752LargeFirstTagged

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace Tariff
open Contacts Paths Batch
def shiftPrice (p : Tariff) (k : Fin 3) (q j : ℕ) (t : Timeline)
    (b : Directions) (n : ℕ) :=
  Cases.payoff (p.ordinary k j t b)
    (fun z a => p.entry k j t b z none (some a))
    (fun z a => p.entry k j t b z (some a) none)
    (((p.terminalRate t : ℚ) / 2048)^n *
      (((Event.width k - 1)^(q-(t.state 0).1.val) : ℕ) : ℚ) / ((Event.width k ^ q : ℕ) : ℚ))

theorem shift_mixture (p : Tariff) (k : Fin 3) (q e j : ℕ) (t : Timeline)
    (ht : admissible k q e t) (hj : j < 36) (b : Directions) (n : ℕ) :
    Cases.mixture p.initial j (p.shiftPrice k q j t b n) =
      ((p.terminalRate t : ℚ) / 2048)^n * p.available k q e j t := by
  have before : p.initial.normal * (∏ z, p.ordinary k j t b z) +
      ∑ i, p.changed k j t b i * ∏ z ∈ univ.erase i, p.ordinary k j t b z =
        p.beforeGuard k q e j t := by
    let B := (p.rates k).exactFlow Rank.alphabet p.initial k j (past (fourth k q) e) e
    have yes (z : Fin 11) : localCap k e z (t.state z.castSucc) (t.state z.succ) (t.arrivals z) ∧
        (True ∨ localCap k (past (fourth k q) e) z (t.state z.castSucc)
          (t.state z.succ) (t.arrivals z)) :=
      ⟨(within_iff k e t).mpr ht.2.1 z,Or.inl trivial⟩
    have x : p.ordinary k j t b = plainAt B t.state t.arrivals := by
      funext z
      simp only [ordinary,entry,Rank.direct_eq,plainAt,B,Rates.exactFlow,buildPiece,
        Entry.cut,if_pos (yes z)]
      rfl
    have y : p.changed k j t b = changeAt B t.state t.arrivals := by
      funext z
      simp only [changed,entry,Rank.direct_eq,changeAt,B,Rates.exactFlow,buildPiece,
        Entry.cut,if_pos (yes z)]
      rfl
    rw [x,y]
    unfold beforeGuard remaining
    rw [mul_one]
  rw [shiftPrice,Cases.mixture_eq _ _ (by omega)]
  unfold available
  rw [← before]
  unfold changed
  ring

theorem sum_le_shift {X : Type} (p : Tariff) (k : Fin 3) (q e j : ℕ) (t : Timeline)
    (ht : admissible k q e t) (hj : j < 36) (dirs : Directions) (n : ℕ)
    (D : Finset X) (age : X → ℕ) (f : X → Change → ℚ)
    (small : ∀ x ∈ D, age x ≤ 6)
    (zero : (∑ x ∈ D with age x = 0, f x .normal) ≤
      p.initial.zero * p.shiftPrice k q j t dirs n .normal)
    (mass : ∀ a : Fin 6, ∀ c, (∑ x ∈ D with age x = a.val+1, f x c) ≤
      p.initial.mass a * p.shiftPrice k q j t dirs n c) :
    (∑ x ∈ D, if age x = 0 then f x .normal else quote (f x) (age x) j) ≤
      ((p.terminalRate t : ℚ) / 2048)^n * p.available k q e j t := by
  rw [← shift_mixture p k q e j t ht hj dirs n,Cases.mixture,← Front.mix_eq _ _ (by omega)]
  exact Front.by_age D age f p.initial j hj _ small zero mass

end Tariff
namespace Tariff
open Contacts PhysicalRanks Paths Batch Donor UnionLaw Refresh Contacts.Sieve.Large BoundaryFrame
open Uniform2752InteriorBandTariff
open _root_.Alias29.Digest (Ticket)

theorem covers_by_age {q : ℕ} (p : Tariff) (P : Plan q) (k : Fin 3) (e j : ℕ) (b : Bool)
    (hj : j < 36) {z u d : ℕ} (vz : Wave.valid q z) (book : Wave.Cyclic.Book q z u d)
    (K : Consts) (hu : 0 < K.weight)
    (check : ∀ s, s < 36 → j < s →
      Sieve.Later.Words.complete K q ((Wave.coverage q z u d).getD s 0) = true)
    (cap : ∀ t, admissible k q e t → ∀ S : Finset (Fin q), S.card = (t.state 0).1.val →
      ∀ n : Fin 5, ∀ δ : Fin n.val → Shift, ∃ dirs : Directions, ∃ f : List Arc → Change → ℚ,
        let D := routes.filter fun xs => triple xs = b
        let price := p.shiftPrice k q j t dirs n.val
        (∀ xs ∈ routes, triple xs = b → ∀ r : Ticket,
          routeAt P k j t S K (termList K q z u d) δ xs r ≤
            avg (fun exit => f xs (selectedChange (Event.path k r) j xs exit))) ∧
        (∑ xs ∈ D with nearTag xs = 0, f xs .normal) ≤ p.initial.zero * price .normal ∧
        ∀ a : Fin 6, ∀ c, (∑ xs ∈ D with nearTag xs = a.val+1, f xs c) ≤
          p.initial.mass a * price c) :
    p.covers P k e j b := by
  refine covers_of_route_prices p P k e j b hj vz book K hu check ?_
  intro t ht S hs n δ
  obtain ⟨dirs,f,localBound,zero,mass⟩ := cap t ht S hs n δ
  refine ⟨f,localBound,?_⟩
  exact p.sum_le_shift k q e j t ht hj dirs n.val (routes.filter fun xs => triple xs = b)
    nearTag f (fun xs hx => near_limit (mem_filter.mp (mem_filter.mp hx).1).2) zero mass

end Tariff
#print axioms Tariff.shift_mixture
#print axioms Tariff.sum_le_shift
#print axioms Tariff.covers_by_age
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
