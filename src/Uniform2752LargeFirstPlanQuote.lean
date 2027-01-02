import Uniform2752LargeFirstFrontWeight
import Uniform2752LargeFirstTariff
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
noncomputable section
open Finset SweepMatrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace Refresh
open Contacts Contacts.Masks Witness PhysicalRanks Paths Batch Donor
open _root_.Alias29.Digest (Ticket)
variable {q : ℕ}

def plainQuote (k : Fin 3) (A : Finset (ℕ × ℕ)) (f : A → Fin q)
    (G : (Fin q → Tape45 (Event.width k)) → ℚ) : ℚ :=
  avg fun v => if ∀ u : A, ((paths45 k v (f u)).site u.val.1).val = u.val.2 then G v else 0

def cappedQuote (k : Fin 3) (r : Ticket) (A : Finset (ℕ × ℕ)) (f : A → Fin q)
    (G : (Fin q → Tape45 (Event.width k)) → ℚ) : ℚ :=
  min (plainQuote k A f G) (guardQuote k r A f G)

theorem fixed_column {X : Type} [Fintype X] [Nonempty X] (x : ℚ) :
    avg (fun _ : X => x) = x := by
  rw [avg,sum_const,card_univ,nsmul_eq_mul,mul_comm]
  exact mul_div_cancel_right₀ _ (by positivity)

theorem front_capped (P : Plan q) (k : Fin 3) (j : ℕ) (b : Bool) (t : Timeline)
    (r : Ticket) (M : Fin 11 → Miss) (S : Finset (Fin q)) (hj : j < 36)
    (A : Finset (ℕ × ℕ)) (f : A → Fin q) (dates : ∀ u ∈ A, datedSite (Event.path k r) u) :
    avg (fun a => if realizes (Event.tapes k a) A f ∧
        Guard (Event.terminal k ∘ a) (Event.terminal k r) then
        frontWeight P k j b t r M S (Event.owner k ∘ a) (Event.tapes k a) else 0) ≤
      cappedQuote k r A f (fun v =>
        frontWeight P k j b t r M S (fun l => (v l).1) (bundle45 k v)) := by
  refine le_min ?_ (front_split P k j b t r M S hj A f dates)
  let G := fun v : Fin q → Tape45 (Event.width k) =>
    if ∀ u : A, ((paths45 k v (f u)).site u.val.1).val = u.val.2 then
      frontWeight P k j b t r M S (fun l => (v l).1) (bundle45 k v) else 0
  letI : Nonempty Column := ⟨(Columns.unpack k false (r,false)).2.1⟩
  change _ ≤ avg G
  have eq : avg (fun v => avg (fun _ : Fin q → Column => G v)) = avg G :=
    congrArg avg (funext fun v => fixed_column (X := Fin q → Column) (G v))
  refine le_trans ?_ eq.le
  refine Columns.compare k (fun _ => false) _ (fun v _ => G v) ?_
  intro a v _ own pos dir _
  have same := weight_before P k j b t r M S hj a (fun l => (v l).1) (bundle45 k v)
    own (fun l i hi => pos l i (hi.trans (by decide)))
      (fun l i hi => dir l i (lt_of_lt_of_le hi (by decide)))
  unfold G
  split
  · next h =>
    have hit := carry_labels h.1 dates (fun _ => false) (by simp) (paths45 k v) pos
    rw [if_pos hit,same]
  split
  · exact frontWeight_nonneg _ _ _ _ _ _ _ _ _ _
  exact le_rfl

end Refresh
end
noncomputable section
open Finset SweepMatrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
namespace Refresh

theorem avg_plan {X I : Type} [Fintype X] {J : I → Type}
    (D : Finset I) (L : ∀ i, Finset (J i)) (cost : I → ℚ)
    (hc : ∀ i ∈ D, 0 ≤ cost i) (F : X → ℚ) (G : ∀ i, J i → X → ℚ)
    (H : ∀ i, J i → ℚ)
    (expand : ∀ x, F x = ∑ i ∈ D, ∑ l ∈ L i, cost i * G i l x)
    (pay : ∀ i ∈ D, ∀ l ∈ L i, avg (G i l) ≤ H i l) :
    avg F ≤ ∑ i ∈ D, ∑ l ∈ L i, cost i * H i l := by
  unfold avg at *
  simp_rw [expand]
  rw [sum_comm,sum_div]
  refine sum_le_sum fun i hi => ?_
  rw [sum_comm,sum_div]
  refine sum_le_sum fun l hl => ?_
  rw [← mul_sum,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (pay i hi l hl) (hc i hi)

theorem flatten_plan {I : Type} {J : I → Type}
    (D : Finset I) (L : ∀ i, Finset (J i)) (cost : I → ℚ)
    (ok : ∀ i, J i → Prop) [∀ i, DecidablePred (ok i)]
    (own count guard pass : Prop) [Decidable own] [Decidable count] [Decidable guard]
    [Decidable pass] (rate value : ℚ) :
    (if own then rate * (if count ∧ guard ∧ pass then
      ∑ i ∈ D, ∑ l ∈ L i, if ok i l then cost i * value else 0 else 0) else 0) =
      ∑ i ∈ D, ∑ l ∈ L i, cost i * (if ok i l ∧ guard then
        (if own ∧ count ∧ pass then rate * value else 0) else 0) := by
  by_cases h : own ∧ count ∧ pass
  · obtain ⟨a,b,c⟩ := h
    by_cases g : guard
    · simp only [a,b,c,g,and_true,if_true,mul_sum]
      refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
      split <;> ring
    simp [a,b,c,g]
  have off : ¬ (own ∧ count ∧ pass) := h
  by_cases o : own
  · have no : ¬ (count ∧ guard ∧ pass) := fun v => h ⟨o,v.1,v.2.2⟩
    simp only [if_pos o,if_neg no,if_neg off,ite_self,mul_zero,sum_const_zero]
  simp [o]

end Refresh
namespace Refresh
open Contacts Paths Batch Start InteriorFold.Bands.Boundary
open Uniform2752InteriorBandTariff
open _root_.Alias29.Digest (Ticket)
variable {q : ℕ}

def planQuote (P : Plan q) (k : Fin 3) (j : ℕ) (b : Bool) (t : Timeline)
    (r : Ticket) (M : Fin 11 → Miss) (S : Finset (Fin q)) (K : Consts) (T : ℕ → Terms) : ℚ :=
  let D := ordinaryDates j M
  let w := Event.path k r
  ∑ m ∈ plans w D j T, ∑ f ∈ legalLabels q (footprint w D m),
    pickCost D K T m * cappedQuote k r (footprint w D m) f
      (fun v => frontWeight P k j b t r M S (fun l => (v l).1) (bundle45 k v))

theorem fixed_mask (P : Plan q) (k : Fin 3) (j : ℕ) (b : Bool) (t : Timeline)
    (r : Ticket) (M : Fin 11 → Miss) (S : Finset (Fin q)) (K : Consts) (T : ℕ → Terms)
    (hj : j < 36) :
    avg (fun a => if occupiedBy (unpackTicket k) (Event.owner k r) a = S then
        maskRate (Event.tapes k a) (Event.path k r) M * labeled P k j b t a r M K T else 0) ≤
      planQuote P k j b t r M S K T := by
  let D := ordinaryDates j M
  let w := Event.path k r
  refine avg_plan (plans w D j T) (fun m => legalLabels q (footprint w D m))
    (pickCost D K T) (fun m _ => prod_nonneg fun _ _ => pricePick_nonneg _ _ _) _
    (fun m f a => if realizes (Event.tapes k a) (footprint w D m) f ∧
      Guard (Event.terminal k ∘ a) (Event.terminal k r) then
      frontWeight P k j b t r M S (Event.owner k ∘ a) (Event.tapes k a) else 0)
    (fun m f => cappedQuote k r (footprint w D m) f
      (fun v => frontWeight P k j b t r M S (fun l => (v l).1) (bundle45 k v))) ?_ ?_
  · intro a
    have eq : occupiedBy (unpackTicket k) (Event.owner k r) a =
        centerSet (Event.owner k r) (Event.owner k ∘ a) := rfl
    unfold labeled summaryTests frontWeight
    rw [eq,selected_before P k b a r (p := Event.tapes k a) hj (fun _ _ _ => rfl),
      (counts_before k a r t (p := Event.tapes k a) (fun _ _ _ => rfl)).eq]
    have h := flatten_plan (plans w D j T) (fun m => legalLabels q (footprint w D m))
      (pickCost D K T) (fun m => realizes (Event.tapes k a) (footprint w D m))
      (centerSet (Event.owner k r) (Event.owner k ∘ a) = S) (counts k a r t)
      (Guard (Event.terminal k ∘ a) (Event.terminal k r))
      (∀ z : Fin 11, Slots.pass j z (M z) (t.state z.castSucc) (t.state z.succ))
      (maskRate (Event.tapes k a) (Event.path k r) M) (selected P k j b a r)
    convert h using 1 <;> congr 4
  intro m hm f _
  exact front_capped P k j b t r M S hj _ f
    (fun _ hu => footprint_date (fun _ hs => mem_range.mp (mem_filter.mp hs).1) hm hu)

end Refresh
namespace Refresh
open Contacts Paths Batch Start
open Uniform2752InteriorBandTariff
open _root_.Alias29.Digest (Ticket)
variable {q : ℕ}

theorem avg_gate {X I : Type} [Fintype X] [Fintype I] (ok : X → Prop) [DecidablePred ok]
    (F : X → ℚ) (G : I → X → ℚ) (H : I → ℚ)
    (bound : ∀ x, F x ≤ ∑ i, G i x)
    (term : ∀ i, avg (fun x => if ok x then G i x else 0) ≤ H i) :
    avg (fun x => if ok x then F x else 0) ≤ ∑ i, H i := by
  refine le_trans ?_ (sum_le_sum (s := univ) fun i _ => term i)
  rw [← avg_label (fun x i => if ok x then G i x else 0)]
  refine avg_order fun x => ?_
  by_cases h : ok x
  · simpa only [h,if_true] using bound x
  simp [h]

theorem schedule_quote (P : Plan q) (k : Fin 3) (j : ℕ) (b : Bool) (t : Timeline)
    (r : Ticket) (S : Finset (Fin q)) (K : Consts) (T : ℕ → Terms) (hj : j < 36) :
    fiber (unpackTicket k) (Event.owner k r) S (scheduledSum P k j b t K T r) /
        ((Event.width k ^ q : ℕ) : ℚ) ≤
      ∑ M, planQuote P k j b t r M S K T := by
  have h := fiber_average (unpackTicket k) (Event.owner k r) S (scheduledSum P k j b t K T r)
  rw [Fintype.card_fin] at h
  rw [← h]
  exact avg_gate _ _ (fun M a => maskRate (Event.tapes k a) (Event.path k r) M *
    labeled P k j b t a r M K T) _ (scheduled_labels P k j b t K T r)
    (fun M => fixed_mask P k j b t r M S K T hj)

end Refresh
namespace Tariff
open Contacts Paths Batch Refresh Start
open Uniform2752InteriorBandTariff

/-- This price includes the full owner mass. The fixed set S specifies
exactly which labels begin on the target. -/
def planBill {q : ℕ} (P : Plan q) (k : Fin 3) (j : ℕ) (b : Bool) (t : Timeline)
    (S : Finset (Fin q)) (K : Consts) (T : ℕ → Terms) : ℚ :=
  avg fun r => (∑ M, planQuote P k j b t r M S K T) * ((Event.width k ^ q : ℕ) : ℚ)

theorem covers_of_plan {q : ℕ} (p : Tariff) (P : Plan q) (k : Fin 3) (e j : ℕ) (b : Bool)
    (hj : j < 36) {z u d : ℕ} (vz : Wave.valid q z) (book : Wave.Cyclic.Book q z u d)
    (K : Consts) (hu : 0 < K.weight)
    (check : ∀ s, s < 36 → j < s →
      Sieve.Later.Words.complete K q ((Wave.coverage q z u d).getD s 0) = true)
    (cap : ∀ t, admissible k q e t → ∀ S : Finset (Fin q), S.card = (t.state 0).1.val →
      planBill P k j b t S K (termList K q z u d) ≤
        (((Event.width k - 1)^(q-(t.state 0).1.val) : ℕ) : ℚ) *
          scheduleBill (p.rates k) Rank.alphabet p.initial k q e j t) :
    p.covers P k e j b := by
  intro t ht S hs
  refine (expanded_fiber P k e j b t S vz book K hu check).trans
    (le_trans ?_ (cap t ht S hs))
  unfold planBill
  apply avg_order
  intro r
  have width : 0 < Event.width k := lt_of_le_of_lt (Nat.zero_le _) (Event.owner k r).isLt
  exact (div_le_iff₀ (by positivity : (0 : ℚ) < ((Event.width k ^ q : ℕ) : ℚ))).mp
    (schedule_quote P k j b t r S K _ hj)

end Tariff
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
