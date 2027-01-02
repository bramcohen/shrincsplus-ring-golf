import Uniform2752LargeFirstMix
import Uniform2752LargeFirstPaidJoint
import Uniform2752LargeFirstPositionCap
import Uniform2752LargeFirstTicketWord
import Uniform2752LargeFirstDirect
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
noncomputable section
open Finset
set_option autoImplicit false
namespace Front

theorem sum_quote_le {X : Type} (D : Finset X) (P : X → Change → ℚ)
    (u : ℚ) (price : Change → ℚ) (d j : ℕ)
    (bound : ∀ c, (∑ x ∈ D, P x c) ≤ u * price c) :
    (∑ x ∈ D, quote (P x) d j) ≤ u * quote price d j := by
  simp only [quote_eq,sum_add_distrib]
  rw [sum_comm,mul_add,mul_sum]
  apply add_le_add
  · refine sum_le_sum fun i _ => ?_
    rw [← sum_div,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (bound _) (by positivity)
  rw [← sum_div,sum_add_distrib,← mul_div_assoc,mul_add]
  exact div_le_div_of_nonneg_right (add_le_add (bound _) (bound _)) (by positivity)

/-- Prices may vary across the routes of the same age. Only their sum
at each fixed change is charged to the corresponding front mass. -/
theorem by_age {X : Type} (D : Finset X) (age : X → ℕ) (P : X → Change → ℚ)
    (v : Front) (j : ℕ) (hj : j < 36) (price : Change → ℚ)
    (small : ∀ x ∈ D, age x ≤ 6)
    (zero : (∑ x ∈ D with age x = 0, P x .normal) ≤ v.zero * price .normal)
    (mass : ∀ z : Fin 6, ∀ c, (∑ x ∈ D with age x = z.val+1, P x c) ≤ v.mass z * price c) :
    (∑ x ∈ D, if age x = 0 then P x .normal else quote (P x) (age x) j) ≤
      v.normal * price .normal + total (v.free j) (fun t => price (.free t)) +
      total (v.force j) (fun t => price (.forced t)) := by
  have ok : ∀ x ∈ D, age x ∈ range 7 := fun x hx => mem_range.mpr (Nat.lt_succ_of_le (small x hx))
  rw [mix_eq v j (by omega),← sum_fiberwise_of_maps_to ok,← Fin.sum_univ_eq_sum_range,
    Fin.sum_univ_succ]
  apply add_le_add
  · refine le_trans (le_of_eq (sum_congr rfl ?_)) zero
    intro x hx
    exact if_pos (mem_filter.mp hx).2
  refine sum_le_sum fun z _ => ?_
  refine le_trans (le_of_eq (sum_congr rfl ?_)) (sum_quote_le _ _ _ _ _ _ (mass z))
  intro x hx
  have eq : age x = z.val+1 := (mem_filter.mp hx).2
  rw [eq,if_neg (Nat.succ_ne_zero _)]

end Front
end
noncomputable section
open Finset SweepMatrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace Tariff
open Contacts PhysicalRanks Paths Batch Donor UnionLaw Refresh
open Uniform2752InteriorBandTariff
open _root_.Alias29.Digest (Ticket)
variable {q : ℕ}

def paidTrial (P : Plan q) (k : Fin 3) (j : ℕ) (b : Bool) (t : Timeline)
    (S : Finset (Fin q)) (K : Consts) (T : ℕ → Terms) (z : Trial k q) :=
  paidMass P k j b t z.1 S K T z.2

theorem paid_le_trial (P : Plan q) (k : Fin 3) (j : ℕ) (b : Bool) (t : Timeline)
    (S : Finset (Fin q)) (K : Consts) (T : ℕ → Terms) :
    paidMean P k j b t S K T ≤
      cappedBill (relSites k) 0 (paidTrial P k j b t S K T) * ((Event.width k ^ q : ℕ) : ℚ) := by
  have dist {A : Type} [Fintype A] (f : A → ℚ) (x : ℚ) :
      avg (fun a => f a * x) = avg f * x := by
    unfold avg
    rw [← sum_mul,div_mul_eq_mul_div]
  unfold paidMean
  rw [dist (fun r => ∑ M, routeMean P k j b t r M S K T)]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact le_trans (avg_order fun r => joint_paid P k j b t r S K T)
    (pool_target (finalSites k) (fun r => (Event.path k r).site 44)
      (fun r => paidMass P k j b t r S K T))

theorem paid_trial_price (P : Plan q) (k : Fin 3) (j : ℕ) (b : Bool) (t : Timeline)
    (S : Finset (Fin q)) (K : Consts) (T : ℕ → Terms) (z : ℕ) (B : ℚ)
    (paid : ∀ n : Fin 5, ∀ d : Fin n.val → Shift,
      positionMass (relSites k) 0 d (paidTrial P k j b t S K T) ≤
        ((z : ℚ) / 2048)^n.val * B) :
    paidMean P k j b t S K T ≤
      guardPrice guardCounts (t.state (Fin.last 11)).1.val z * B *
        ((Event.width k ^ q : ℕ) : ℚ) := by
  refine (paid_le_trial P k j b t S K T).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  refine price_from_positions (relSites (q := q) k) 0 (t.state (Fin.last 11)).1.val z
    (paidTrial P k j b t S K T) ?_ ?_ B paid
  · intro v
    unfold paidTrial
    exact paid_nonneg P k j b t v.1 S K T v.2
  intro v live
  unfold relSites
  rw [center_zero]
  exact paid_count P k j b t v.1 S K T v.2 live

def paidPositionCap (p : Tariff) (P : Plan q) (k : Fin 3) (e j : ℕ) (b : Bool)
    (K : Consts) (T : ℕ → Terms) : Prop :=
  ∀ t, admissible k q e t → ∀ S : Finset (Fin q), S.card = (t.state 0).1.val →
    ∀ n : Fin 5, ∀ d : Fin n.val → Shift,
      positionMass (relSites k) 0 d (paidTrial P k j b t S K T) ≤
        ((p.terminalRate t : ℚ) / 2048)^n.val * p.available k q e j t

theorem covers_of_paid_positions (p : Tariff) (P : Plan q) (k : Fin 3) (e j : ℕ) (b : Bool)
    (hj : j < 36) {z u d : ℕ} (vz : Wave.valid q z) (book : Wave.Cyclic.Book q z u d)
    (K : Consts) (hu : 0 < K.weight)
    (check : ∀ s, s < 36 → j < s →
      Sieve.Later.Words.complete K q ((Wave.coverage q z u d).getD s 0) = true)
    (cap : p.paidPositionCap P k e j b K (termList K q z u d)) :
    p.covers P k e j b := by
  refine covers_of_paid p P k e j b hj vz book K hu check fun t ht S hs => ?_
  refine (paid_le_mean P k j b t S K _ hj).trans ?_
  exact (paid_trial_price P k j b t S K _ _ _ (cap t ht S hs)).trans_eq
    (scale_available p k q e j t)

end Tariff
end
noncomputable section
open Finset SweepMatrix
open scoped Classical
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
end
noncomputable section
open Finset SweepMatrix
open scoped Classical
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
end
noncomputable section
open Finset SweepMatrix
open scoped Classical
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
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
