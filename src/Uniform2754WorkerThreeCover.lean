import Uniform2754WorkerThreeBoxes
import Uniform2754WorkerThreeFour

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Four
open Contacts Batch Paths Finset CubicFee
open _root_.Alias29.Digest (Ticket)
open _root_.Uniform2754.ThreeFold _root_.Uniform2754.BlockFold
open scoped Classical
noncomputable section

/-- One description before assigning the three marked sources. The fourth
helper ranges over its own set. Each chain is attached to a physical carrier. -/
structure Parcel (r : Ticket) (s : Fin 3) (n l i : ℕ) where
  car : Carrier (Event.path 0) 0 r 27 s
  chains : List (Chain car)
  schedule : chains.map (fun x => x.goal.age) = calendarSlots 0 i (n-i) l
  fourth : Finset Ticket

variable {r : Ticket} {s : Fin 3} {n l i : ℕ}

def rectangle (t : Finset Ticket) (S : Fin 3 → Finset Ticket) (a : Bucket 4) :=
  Masks.ind (a (Fin.last 3) ∈ t ∧ ∀ h : Fin 3, a h.castSucc ∈ S h)

def hits (P : Parcel r s n l i) (a : Bucket 4) :=
  let A := P.car
  let f := fun S => rectangle P.fourth S a
  match P.chains with
  | [] => f A.S
  | [x] => ∑ u, f (fun h => if h=u then x.W h else A.S h)
  | [x,y] => ∑ u, ∑ v, if u ≠ v then
      f (fun h => if h=u then x.W h else if h=v then y.W h else A.S h) else 0
  | [x,y,z] => ∑ u, ∑ v, ∑ w, if u ≠ v ∧ v ≠ w ∧ u ≠ w then
      f (fun h => if h=u then x.W h else if h=v then y.W h else if h=w then z.W h else A.S h)
    else 0
  | _ => 0

def parcelCost (P : Parcel r s n l i) : ℚ :=
  (P.fourth.card : ℚ) * CubicFee.allowance P.car P.chains / Fintype.card (Bucket 4)

abbrev Family :=
  ∀ (r : Ticket) (s : Fin 3), State → ∀ n l i : ℕ, Finset (Parcel r s n l i)

def available (pre : ℕ → ℕ → ℚ) (T : Values) (w : State) (n l i : ℕ) : ℚ :=
  let U := 5-w.1.k-3
  let f := w.2+w.1.x+w.1.y-n
  let d := w.1.z-l
  if w.1.k+3 ≤ 5 ∧ n ≤ w.1.x+w.1.y ∧ l ≤ w.1.z ∧ f+d ≤ U then
    1025/1024 * pre w.1.k f * T w *
      w.1.x.choose i * w.1.y.choose (n-i) * w.1.z.choose l *
      (U-f).descFactorial d / 2048^d
  else 0

/-- Open q=4, width=16, j=27 obligation. Overlap is permitted. Prefix
and return charges must pay the entire family, including inward turns. -/
structure CoverFamily (F : Family) : Prop where
  covers : ∀ r s a, Masks.ind (pins 27 0 a r (names s)) ≤
    ∑ w ∈ _root_.Uniform2754.ThreeFold.start 5, ∑ n ∈ range 4, ∑ l ∈ range (4-n),
      ∑ i ∈ range (n+1), ∑ P ∈ F r s w n l i, hits P a

def Fits (pre : ℕ → ℕ → ℚ) (T : Values) (F : Family) : Prop :=
  ∀ s w, w ∈ _root_.Uniform2754.ThreeFold.start 5 → ∀ n ∈ range 4,
    ∀ l ∈ range (4-n), ∀ i ∈ range (n+1),
      24 * avg (fun r => ∑ P ∈ F r s w n l i, parcelCost P) ≤ available pre T w n l i

theorem rectangle_sum (t : Finset Ticket) (S : Fin 3 → Finset Ticket) :
    (∑ a : Bucket 4, rectangle t S a) = (t.card : ℚ) * box S := by
  let U := Fintype.piFinset S
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin 4 => Ticket)), Fintype.sum_prod_type]
  have e (x : Ticket) (v : Fin 3 → Ticket) :
      rectangle t S (Fin.snoc v x) = Masks.ind (x ∈ t) * Masks.ind (v ∈ U) := by
    simp only [rectangle, Fin.snoc_last, Fin.snoc_castSucc, U, Fintype.mem_piFinset, Masks.ind]
    split_ifs <;> first | rfl | simp_all
  change (∑ x : Ticket, ∑ v : Fin 3 → Ticket, rectangle t S (Fin.snoc v x)) = _
  simp only [e, ← mul_sum, ← sum_mul]
  have mass {Y : Type} [Fintype Y] (V : Finset Y) :
      (∑ y, Masks.ind (y ∈ V)) = (V.card : ℚ) := by
    rw [← sum_subset (subset_univ V) (fun y _ hy => by rw [Masks.ind, if_neg hy])]
    rw [sum_congr rfl (g:=fun _ => (1:ℚ)) (fun y hy => by rw [Masks.ind, if_pos hy])]
    simp
  rw [mass, mass, show U = Fintype.piFinset S from rfl, Fintype.card_piFinset, Nat.cast_prod]
  rfl

private theorem exchange {Y : Type} [Fintype Y] (f : Bucket 4 → Y → ℚ) :
    (∑ a, ∑ y, f a y) = ∑ y, ∑ a, f a y := sum_comm

theorem hits_sum (P : Parcel r s n l i) :
    (∑ a, hits P a) = (P.fourth.card : ℚ) * CubicFee.count P.car P.chains := by
  unfold hits
  rcases h : P.chains with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w,ws⟩⟩⟩⟩ <;>
    simp only [CubicFee.count, exchange, sum_ite_irrel, sum_const_zero, rectangle_sum,
      mul_sum, mul_ite, mul_zero]

def multiplier (s : Fin 3) (n l i : ℕ) :=
  coefficient (far s) (near s) 0 i (n-i) l *
    (i.factorial * (n-i).factorial * l.factorial : ℚ)

theorem hits_avg (P : Parcel r s n l i) (hn : n+l ≤ 3) (hi : i ≤ n) :
    avg (hits P) ≤ parcelCost P * multiplier s n l i := by
  have hc := CubicFee.scheduled (by omega : i+(n-i)+l ≤ 3) P.chains P.schedule
  rw [div_le_iff₀ (by positivity)] at hc
  rw [avg, hits_sum]
  apply (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg P.fourth.card))
    (Nat.cast_nonneg _)).trans_eq
  unfold parcelCost multiplier
  ring

variable {pre : ℕ → ℕ → ℚ} {T : Values} {F : Family}

private theorem avg_sum {Y Z : Type} [Fintype Y] (S : Finset Z) (f : Y → Z → ℚ) :
    avg (fun y => ∑ z ∈ S, f y z) = ∑ z ∈ S, avg (fun y => f y z) := by
  unfold avg
  rw [sum_comm, sum_div]

private theorem lane (fit : Fits pre T F) (s : Fin 3)
    (w : State) (hw : w ∈ _root_.Uniform2754.ThreeFold.start 5)
    (hn : n ∈ range 4) (hl : l ∈ range (4-n)) (hi : i ∈ range (n+1)) :
    24 * avg (fun r => ∑ P ∈ F r s w n l i, avg (hits P)) ≤
      available pre T w n l i * multiplier s n l i := by
  have hm : 0 ≤ multiplier s n l i := by unfold multiplier coefficient; positivity
  apply le_trans _ (mul_le_mul_of_nonneg_right (fit s w hw n hn l hl i hi) hm)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [mul_comm _ (multiplier ..), ← avgTimes]
  apply avgMono
  intro t
  rw [mul_sum]
  apply sum_le_sum
  intro P _
  rw [mul_comm]
  exact hits_avg P (by have := mem_range.mp hl; omega) (by have := mem_range.mp hi; omega)

def bill (pre : ℕ → ℕ → ℚ) (T : Values) (s : Fin 3) (w : State) :=
  ∑ n ∈ range 4, ∑ l ∈ range (4-n), ∑ i ∈ range (n+1),
    available pre T w n l i * multiplier s n l i

theorem signature (c : CoverFamily F) (fit : Fits pre T F) (s : Fin 3) :
    24 * avg (fun r => avg (fun a => Masks.ind (pins 27 0 a r (names s)))) ≤
      ∑ w ∈ _root_.Uniform2754.ThreeFold.start 5, bill pre T s w := by
  apply (mul_le_mul_of_nonneg_left (avgMono fun t => avgMono (c.covers t s))
    (by norm_num : (0:ℚ) ≤ 24)).trans
  simp only [avg_sum, mul_sum, bill]
  refine sum_le_sum fun w hw => sum_le_sum fun n hn => sum_le_sum fun l hl =>
    sum_le_sum fun i hi => lane fit s w hw hn hl hi

theorem bill_eq (pre : ℕ → ℕ → ℚ) (T : Values) (w : State) :
    (∑ s, bill pre T s w) = 1025/1024 * (incoming 5 27 pre w * T w) := by
  unfold bill CubicFee.incoming
  dsimp only
  rw [sum_comm, sum_mul, mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [sum_comm, sum_mul, mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_comm]
  unfold available
  dsimp only
  split
  · simp only [CubicFee.paid, CubicFee.fees, show lag 27 = 0 by decide, multiplier, sum_mul, mul_sum, sum_div,
      Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
    refine sum_congr rfl fun i _ => sum_congr rfl fun s _ => ?_
    ring
  · simp

theorem ordered_bound (c : CoverFamily F) (fit : Fits pre T F)
    (hp : ∀ a f, 0 ≤ pre a f) (ht : ∀ w, 0 ≤ T w) :
    ordered 0 27 ≤ 1025/1024 * _root_.Uniform2754.ThreeFold.price 5 27 pre T := by
  have he (s : Fin 3) (t : Ticket) :
      avg (fun a => Masks.ind (pins 27 0 a t (names s))) =
        ∑ v : Reports 0 27 t, tripleMass 0 27 t s v * restMass 0 27 t v := by
    rw [expandAt, split]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (incoming_price (j:=27) (by decide) hp 5 ht) (by norm_num))
  unfold ordered
  simp_rw [← he]
  rw [mul_sum]
  apply (sum_le_sum fun s _ => signature c fit s).trans_eq
  rw [sum_comm, EntryMix, mul_sum]
  exact sum_congr rfl fun w _ => bill_eq pre T w

theorem CoverFamily.target (c : CoverFamily F) {R : _root_.Uniform2754.ThreeFold.Rates}
    {terminal : ℕ → ℕ → ℚ} (hp : ∀ a f, 0 ≤ pre a f)
    (ht : ∀ w, 0 ≤ foldVal (kernel 6 R) (blocks 27) (seed 6 terminal) w)
    (fit : Fits pre (foldVal (kernel 6 R) (blocks 27) (seed 6 terminal)) F) :
    physicalDomination 27 0 3 (firstThree (by decide)) R pre terminal :=
  Four.target (ordered_bound c fit hp ht)

#print axioms CoverFamily.target
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Four
