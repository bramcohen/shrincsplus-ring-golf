import Uniform2754ChainLateProofTrafficCount
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


open Reentry.Paired Reentry.Paired.Forest Paths

structure Signal where
  active : Bool
  direct : Bool
  sib : Bool
  pair : Bool → Bool
  ending : Bool
  deriving DecidableEq, Fintype

def signal (k : Fin 3) (x y : Ticket) (r t : ℕ) : Signal where
  active := decide (t < r)
  direct := decide (t < r ∧ ∃ bit, directObservation (Event.path k x) (Event.path k y) t bit)
  sib := decide (t < r ∧ (Event.path k y).site (t+1) = Sibling (Event.path k x) t)
  pair o := decide (t < r ∧ (Event.path k y).site t =
    Reentry.pairSite ((Event.path k x).site t) ((Event.path k x).dir (t-1)) o)
  ending := decide (r = t+1 ∧ ¬together k x y t)

variable {B : Type} [Fintype B] [DecidableEq B]

def signalTally (h : B → ℕ) (f : B → Bool) := ∑ v, if f v then h v else 0

theorem signalTallyEq (g : Fin n → B) (f : B → Bool) :
    signalTally (freq g) f = (univ.filter fun i => f (g i) = true).card := by
  unfold signalTally
  have eq := sum_fiberwise_of_maps_to (fun i (_ : i ∈ (univ : Finset (Fin n))) => mem_univ (g i))
    (fun i => if f (g i) then 1 else (0 : ℕ))
  have z : (univ.filter fun i => f (g i) = true).card =
      ∑ i, if f (g i) then 1 else (0 : ℕ) := by simp
  rw [z, ← eq]
  apply sum_congr rfl
  intro v _
  symm
  calc
    _ = ∑ _i ∈ univ.filter (fun i => g i = v), if f v then 1 else (0 : ℕ) := by
      apply sum_congr rfl
      intro i hi
      rw [(mem_filter.mp hi).2]
    _ = _ := by cases h : f v <;> simp [freq]

def readTraffic (h : B → ℕ) (s : B → Signal) : Traffic where
  active := signalTally h (fun b => (s b).active)
  single := 0 < signalTally h (fun b => (s b).direct)
  sibling := 0 < signalTally h (fun b => (s b).sib)
  pair o := 0 < signalTally h (fun b => (s b).pair o)
  stops := signalTally h (fun b => (s b).ending)

theorem readTrafficEq (k : Fin 3) (x : Ticket) (y : Bucket n) (r : Fin n → ℕ) (t : ℕ)
    (g : Fin n → B) (s : B → Signal)
    (m : ∀ i, s (g i) = signal k x (y i) (r i) t) :
    readTraffic (freq g) s = traffic k x y r t := by
  simp only [readTraffic,traffic,ending,signalTallyEq,m,signal,decide_eq_true_eq,
    card_pos,Finset.Nonempty,mem_filter,mem_univ,true_and]

open Single
open _root_.Alias29.CDF
#print axioms readTrafficEq
theorem typeProduct (g : Fin n → B) (f : B → ℚ) :
    (∏ i, f (g i)) = ∏ v, f v ^ freq g v := by
  rw [← prod_fiberwise_of_maps_to (fun i _ => mem_univ (g i)) (fun i => f (g i))]
  apply prod_congr rfl
  intro v _
  unfold freq
  rw [← prod_const]
  apply prod_congr rfl
  intro i hi
  rw [(mem_filter.mp hi).2]

def slotByType (j : ℕ) (h : B → ℕ) (q : Fin 11 → B → Choice) (b : Fin 11) (d : Mask) :=
  if 4*b.val ≤ j then
    avg fun a => ∑ z : Masks.Mask, orientation (fixedMask (j-4*b.val) d) z *
      ∏ v, stripAt b (j-4*b.val) (q b v) a z ^ h v
  else 1

theorem readSlot {y : Bucket n} {r : Fin n → ℕ} {q : Fin 11 → Fin n → Choice}
    (g : Fin n → B) (Q : Fin 11 → B → Choice)
    (m : matchesRow k x y r j q)
    (m' : matchesRow k x y r j (fun b i => Q b (g i))) :
    oneSlotCost j q = slotByType j (freq g) Q := by
  funext b d
  unfold oneSlotCost slotByType
  split
  · rename_i hb
    have e : digitCost b (j-4*b.val) d (q b) =
        digitCost b (j-4*b.val) d (fun i => Q b (g i)) := by
      rw [← averageTest,← averageTest]
      apply congrArg avg
      funext z
      apply congrArg Masks.ind
      apply propext
      unfold ShortMask
      apply forall_congr'
      intro i
      apply forall_congr'
      intro hi
      have e : hitAt b (q b) z i ↔ hitAt b (fun l => Q b (g l)) z i := by
        unfold hitAt
        apply exists_congr
        intro l
        rw [← m b i (by omega) l, m' b i (by omega) l]
      rw [e]
    rw [e]
    unfold digitCost
    apply congrArg avg
    funext a
    apply sum_congr rfl
    intro z _
    exact congrArg (fun t : ℚ => orientation (fixedMask (j-4*b.val) d) z * t)
      (typeProduct g (fun v => stripAt b (j-4*b.val) (Q b v) a z))
  · rfl

#print axioms readSlot
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
