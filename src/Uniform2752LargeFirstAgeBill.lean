import Uniform2752LargeFirstShiftPrice

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset SweepMatrix
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace Front
open Contacts Paths Batch UnionLaw Refresh BoundaryFrame
open _root_.Alias29.Digest (Ticket)

def ageBill {X : Type} (D : Finset X) (age : X → ℕ) (F : X → Ticket → ℚ)
    (d : ℕ) (r : Ticket) := ∑ x ∈ D with age x = d, F x r

/-- The price can be bounded after summing all routes of the same age
at a fixed target. The bound then averages over the original tickets. -/
theorem grouped {X : Type} (v : Front) (D : Finset X) (age : X → ℕ)
    (F : X → Ticket → ℚ) (k : Fin 3) (j : ℕ) (early : j < 36) (p : Change → ℚ)
    (small : ∀ x ∈ D, age x ≤ 6)
    (zero : ∀ r, ageBill D age F 0 r ≤ v.zero * p .normal)
    (mass : ∀ a : Fin 6, ∀ r, ageBill D age F (a.val+1) r ≤
      v.mass a * avg (fun exit => p (scan (withExit (Event.path k r) j (a.val+1) exit) (a.val+1) j))) :
    (∑ x ∈ D, avg (F x)) ≤ Cases.mixture v j p := by
  have maps : ∀ x ∈ D, age x ∈ range 7 := fun x hx => mem_range.mpr (Nat.lt_succ_of_le (small x hx))
  have exchange (d : ℕ) : (∑ x ∈ D with age x = d, avg (F x)) = avg (ageBill D age F d) := by
    unfold ageBill avg
    rw [← sum_div,sum_comm]
  rw [Cases.mixture,← sum_fiberwise_of_maps_to maps,← Fin.sum_univ_eq_sum_range,Fin.sum_univ_succ]
  refine add_le_add ?_ (sum_le_sum fun a _ => ?_)
  · rw [exchange]
    refine (avg_order zero).trans_eq ?_
    rw [avg,sum_const,card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ (by positivity)]
  rw [exchange]
  refine (avg_order (mass a)).trans_eq ?_
  let f := fun x : Ticket × Bool =>
    p (scan (withExit (Event.path k x.1) j (a.val+1) x.2) (a.val+1) j)
  have scale (u : ℚ) (g : Ticket → ℚ) : avg (fun r => u * g r) = u * avg g := by
    unfold avg
    rw [← mul_sum,mul_div_assoc]
  rw [scale]
  exact congrArg (v.mass a * ·) ((avg_pair f).trans (ticket_word k (by omega) p))

end Front
namespace Tariff
open Contacts PhysicalRanks Paths Batch Donor UnionLaw Refresh Contacts.Sieve.Large BoundaryFrame
open Uniform2752InteriorBandTariff
open _root_.Alias29.Digest (Ticket)

theorem covers_grouped {q : ℕ} (p : Tariff) (P : Plan q) (k : Fin 3) (e j : ℕ) (b : Bool)
    (hj : j < 36) {z u d : ℕ} (vz : Wave.valid q z) (book : Wave.Cyclic.Book q z u d)
    (K : Consts) (hu : 0 < K.weight)
    (check : ∀ s, s < 36 → j < s →
      Sieve.Later.Words.complete K q ((Wave.coverage q z u d).getD s 0) = true)
    (cap : ∀ t, admissible k q e t → ∀ S : Finset (Fin q), S.card = (t.state 0).1.val →
      ∀ n : Fin 5, ∀ δ : Fin n.val → Shift, ∃ dirs : Directions,
        let D := routes.filter fun xs => triple xs = b
        let F := routeAt P k j t S K (termList K q z u d) δ
        let price := p.shiftPrice k q j t dirs n.val
        (∀ r, Front.ageBill D nearTag F 0 r ≤ p.initial.zero * price .normal) ∧
        ∀ a : Fin 6, ∀ r, Front.ageBill D nearTag F (a.val+1) r ≤
          p.initial.mass a * avg (fun exit =>
            price (scan (withExit (Event.path k r) j (a.val+1) exit) (a.val+1) j))) :
    p.covers P k e j b := by
  refine covers_of_paid_positions p P k e j b hj vz book K hu check ?_
  intro t ht S hs n δ
  obtain ⟨dirs,zero,mass⟩ := cap t ht S hs n δ
  rw [paid_split,← shift_mixture p k q e j t ht hj dirs n.val]
  exact Front.grouped p.initial (routes.filter fun xs => triple xs = b) nearTag
    (routeAt P k j t S K (termList K q z u d) δ) k j hj _
    (fun xs hx => near_limit (mem_filter.mp (mem_filter.mp hx).1).2) zero mass

end Tariff
#print axioms Front.grouped
#print axioms Tariff.covers_grouped
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
