import Uniform2752LargeFirstPaidTrial
import Uniform2752LargeFirstTicketWord

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace UnionLaw
open Contacts PhysicalRanks
variable {I R V L : Type} [Fintype R] [Fintype V] [Fintype L] {h : ℕ}

theorem position_sum (s : V → L → Site) (x : Site) (d : Fin h → Shift)
    (D : Finset I) (Y : I → V → ℚ) :
    positionMass s x d (fun v => ∑ i ∈ D, Y i v) = ∑ i ∈ D, positionMass s x d (Y i) := by
  unfold positionMass
  symm
  rw [sum_comm]
  symm
  refine sum_congr rfl fun g _ => ?_
  unfold avg
  simp only [← sum_div]
  symm
  rw [sum_comm]
  symm
  refine congrArg (· / (Fintype.card V : ℚ)) (sum_congr rfl fun v _ => ?_)
  by_cases h : positioned (s v) x g d <;> simp [h]

theorem position_pair (s : R × V → L → Site) (x : Site) (d : Fin h → Shift)
    (Y : R × V → ℚ) :
    positionMass s x d Y =
      avg (fun r => positionMass (fun v => s (r,v)) x d (fun v => Y (r,v))) := by
  unfold positionMass
  rw [avg_label]
  refine sum_congr rfl fun g _ => ?_
  exact (avg_pair (fun z => if positioned (s z) x g d then Y z else 0)).symm

end UnionLaw

namespace Tariff
open Contacts PhysicalRanks Paths Batch Donor UnionLaw Refresh Contacts.Sieve.Large BoundaryFrame
open Uniform2752InteriorBandTariff
open _root_.Alias29.Digest (Ticket)
variable {q h : ℕ}

def routeAt (P : Plan q) (k : Fin 3) (j : ℕ) (t : Timeline)
    (S : Finset (Fin q)) (K : Consts) (T : ℕ → Terms) (d : Fin h → Shift)
    (xs : List Arc) (r : Ticket) : ℚ :=
  positionMass (fun v => relSites k (r,v)) 0 d (fun v => ∑ M, oneMass P k j xs t r M S K T v)

theorem paid_split (P : Plan q) (k : Fin 3) (j : ℕ) (b : Bool) (t : Timeline)
    (S : Finset (Fin q)) (K : Consts) (T : ℕ → Terms) (d : Fin h → Shift) :
    positionMass (relSites k) 0 d (paidTrial P k j b t S K T) =
      ∑ xs ∈ routes with triple xs = b, avg (routeAt P k j t S K T d xs) := by
  let Y := fun (xs : List Arc) (v : Trial k q) => ∑ M, oneMass P k j xs t v.1 M S K T v.2
  have eq : paidTrial P k j b t S K T =
      fun v => ∑ xs ∈ routes with triple xs = b, Y xs v := by
    funext v
    unfold paidTrial paidMass Y
    rw [sum_comm]
  rw [eq,position_sum]
  exact sum_congr rfl fun xs _ => position_pair _ _ _ (Y xs)

theorem paid_routes_le (P : Plan q) (k : Fin 3) (j : ℕ) (b : Bool) (t : Timeline)
    (S : Finset (Fin q)) (K : Consts) (T : ℕ → Terms) (d : Fin h → Shift)
    (early : j < 36) (p : List Arc → Change → ℚ)
    (bound : ∀ xs ∈ routes, triple xs = b → ∀ r : Ticket,
      routeAt P k j t S K T d xs r ≤
        avg (fun exit => p xs (selectedChange (Event.path k r) j xs exit))) :
    positionMass (relSites k) 0 d (paidTrial P k j b t S K T) ≤
      ∑ xs ∈ routes with triple xs = b, nearPrice (p xs) xs j := by
  rw [paid_split]
  refine sum_le_sum fun xs mem => ?_
  obtain ⟨hr,hb⟩ := mem_filter.mp mem
  have e : Enumerated xs := (mem_filter.mp hr).2
  refine (avg_order (bound xs hr hb)).trans_eq ?_
  let f := fun x : Ticket × Bool => p xs (selectedChange (Event.path k x.1) j xs x.2)
  exact (avg_pair f).trans (selected_mean k early (p xs) e)

theorem covers_of_route_prices (p : Tariff) (P : Plan q) (k : Fin 3) (e j : ℕ) (b : Bool)
    (hj : j < 36) {z u d : ℕ} (vz : Wave.valid q z) (book : Wave.Cyclic.Book q z u d)
    (K : Consts) (hu : 0 < K.weight)
    (check : ∀ s, s < 36 → j < s →
      Sieve.Later.Words.complete K q ((Wave.coverage q z u d).getD s 0) = true)
    (cap : ∀ t, admissible k q e t → ∀ S : Finset (Fin q), S.card = (t.state 0).1.val →
      ∀ n : Fin 5, ∀ δ : Fin n.val → Shift, ∃ price : List Arc → Change → ℚ,
        (∀ xs ∈ routes, triple xs = b → ∀ r : Ticket,
          routeAt P k j t S K (termList K q z u d) δ xs r ≤
            avg (fun exit => price xs (selectedChange (Event.path k r) j xs exit))) ∧
        (∑ xs ∈ routes with triple xs = b, nearPrice (price xs) xs j) ≤
          ((p.terminalRate t : ℚ) / 2048)^n.val * p.available k q e j t) :
    p.covers P k e j b := by
  refine covers_of_paid_positions p P k e j b hj vz book K hu check ?_
  intro t ht S hs n δ
  obtain ⟨price,localBound,total⟩ := cap t ht S hs n δ
  exact (paid_routes_le P k j b t S K _ δ hj price localBound).trans total

end Tariff
#print axioms UnionLaw.position_sum
#print axioms UnionLaw.position_pair
#print axioms Tariff.paid_split
#print axioms Tariff.paid_routes_le
#print axioms Tariff.covers_of_route_prices
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
