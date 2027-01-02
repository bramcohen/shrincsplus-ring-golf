import Uniform2754ChainLateProofDpTurns
import Uniform2754ChainLateProofDpBox
import Uniform2754ChainLateProofDpPaymentCover
import Uniform2754ChainLateProofDpModes
import Uniform2754ChainLateProofDpShape
import Uniform2754ChainLateProofDpCrowdFee
import Uniform2754ChainLateProofDpResolution
import Uniform2754ChainLateProofDpStable
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
noncomputable section
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
set_option maxHeartbeats 2400000
namespace StopCover
namespace Ranked
open CensusDp
variable {n j t : ℕ} {k : Fin 3} {E B : Type}

def turnsAt (t : ℕ) (C : Finset (Fin n)) (turn : Bool) (bits : Fin n → Bool)
    (d : Sample n j) :=
  Event.turn d.1 t = turn ∧ ∀ i ∈ C, Event.turn (d.2.1 i) t = bits i

theorem pay_turns (R : Sample n j → E → Prop) (cost : E → ℚ) (U : Finset (Sample n j))
    (X : Ticket → Prop) (Y : Fin n → Ticket → Prop) (x : Ticket) (y : Bucket n)
    (ht : t < 46) (C : Finset (Fin n)) (eq : X = pathPrefix k x t)
    (lanes : ∀ i ∈ C, Y i = pathPrefix k (y i) t)
    (S : Finset B) (turn : B → Bool) (bits : B → Fin n → Bool) (w : B → ℚ)
    (hit : ∀ d ∈ U, ∃ s ∈ S, turnsAt t C (turn s) (bits s) d)
    (part : ∀ s ∈ S, Pays R cost (U.filter (turnsAt t C (turn s) (bits s)))
      (boxMass (fixedTurn X t (turn s)) (fixLanes Y t C (bits s)) * w s)) :
    Pays R cost U (boxMass X Y * ((∑ s ∈ S, w s) * (1/2)^(C.card+1))) := by
  let F := fun s => U.filter (turnsAt t C (turn s) (bits s))
  have cover (d : Sample n j) (m : d ∈ U) : ∃ s ∈ S, d ∈ F s := by
    obtain ⟨s,hs,h⟩ := hit d m
    exact ⟨s,hs,mem_filter.mpr ⟨m,h⟩⟩
  refine (Pays.sum S F (fun s => boxMass (fixedTurn X t (turn s))
    (fixLanes Y t C (bits s)) * w s) cover part).mono Subset.rfl ?_
  rw [sum_mul,mul_sum]
  apply sum_le_sum
  intro s _
  unfold boxMass
  rw [prefix_half _ _ ht eq,lanes_half _ _ ht _ lanes,pow_succ (1/2:ℚ) C.card]
  exact le_of_eq (by ring)

end Ranked
end StopCover
end
noncomputable section
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
set_option maxHeartbeats 2400000
namespace StopCover
namespace Ranked
open CensusDp
variable {n j t : ℕ} {k : Fin 3} {E B : Type}

def surviveSet (t : ℕ) (C : Finset (Fin n)) (d : Sample n j) :=
  C.filter fun i => Event.turn (d.2.1 i) t = Event.turn d.1 t

def liveBits (S : Finset (Fin n)) (a : Bool) (i : Fin n) :=
  if i ∈ S then a else !a

theorem bits_agree (C S : Finset (Fin n)) (d : Sample n j) (h : surviveSet t C d = S)
    (i : Fin n) (m : i ∈ C) : Event.turn (d.2.1 i) t = liveBits S (Event.turn d.1 t) i := by
  simp only [←h,liveBits,surviveSet,mem_filter,m,true_and]
  cases Event.turn (d.2.1 i) t <;> cases Event.turn d.1 t <;> decide

def pairBits (S : Finset (Fin n)) (i q : Fin n) (s : Bool × Bool × Bool) (l : Fin n) :=
  if l = i then s.2.1 else if l = q then s.2.2 else liveBits S s.1 l

variable (R : Sample n j → E → Prop) (cost : E → ℚ) (U : Finset (Sample n j))
    (X : Ticket → Prop) (Y : Fin n → Ticket → Prop) (x : Ticket) (y : Bucket n)
    (ht : t < 46) (C S : Finset (Fin n)) (eq : X = pathPrefix k x t)
    (surv : ∀ d ∈ U, surviveSet t C d = S)
include ht eq surv

theorem pay_single (lanes : ∀ i ∈ C, Y i = pathPrefix k (y i) t)
    (v : ℚ) (part : ∀ c, Pays R cost (U.filter (turnsAt t C c (liveBits S c)))
      (boxMass (fixedTurn X t c) (fixLanes Y t C (liveBits S c)) * v)) :
    Pays R cost U (boxMass X Y * (v / 2^C.card)) := by
  have h := pay_turns R cost U X Y x y ht C eq lanes univ id (liveBits S) (fun _ => v)
    (fun d m => ⟨_,mem_univ _,rfl,bits_agree C S d (surv d m)⟩) (fun c _ => part c)
  refine h.mono Subset.rfl (le_of_eq ?_)
  rw [Fintype.sum_bool,pow_succ (1/2:ℚ) C.card,one_div,inv_pow]
  ring

theorem pay_pair (i q : Fin n) (ne : i ≠ q) (oi : i ∉ C) (oq : q ∉ C)
    (lanes : ∀ l ∈ insert i (insert q C), Y l = pathPrefix k (y l) t)
    (a rebate : Bool) (v : ℕ → ℚ) (part : ∀ s : Bool × Bool × Bool,
      let L := insert i (insert q C)
      let f := pairBits S i q s
      Pays R cost (U.filter (turnsAt t L s.1 f))
        (boxMass (fixedTurn X t s.1) (fixLanes Y t L f) *
          pairCost a rebate (fun m => v m.val) s.1 s.2.1 s.2.2)) :
    Pays R cost U (boxMass X Y * (modeSum true rebate v / 2^C.card)) := by
  let w := fun s : Bool × Bool × Bool => pairCost a rebate (fun m => v m.val) s.1 s.2.1 s.2.2
  refine (pay_turns R cost U X Y x y ht (insert i (insert q C)) eq lanes univ Prod.fst
    (pairBits S i q) w ?_ (fun s _ => part s)).mono Subset.rfl (le_of_eq ?_)
  · intro d m
    refine ⟨(Event.turn d.1 t,Event.turn (d.2.1 i) t,Event.turn (d.2.1 q) t),
      mem_univ _,rfl,?_⟩
    intro l hl
    simp only [mem_insert] at hl
    rcases hl with rfl | rfl | h
    · simp [pairBits]
    · simp [pairBits,ne.symm]
    · have li : l ≠ i := by rintro rfl; contradiction
      have lq : l ≠ q := by rintro rfl; contradiction
      simp [pairBits,li,lq,bits_agree C S d (surv d m) l h]
  · apply congrArg (boxMass X Y * ·)
    rw [card_insert_of_notMem (by simp [ne,oi]),card_insert_of_notMem oq,
      ←mode_mean a,if_pos rfl]
    simp only [avg,Fintype.sum_prod_type,w,Fintype.card_bool,pow_succ (1/2:ℚ),
      ←Finset.sum_div,one_div,inv_pow]
    norm_num
    ring

end Ranked
end StopCover
end
noncomputable section
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
set_option maxHeartbeats 2400000
namespace StopCover
namespace Ranked
open CensusDp
variable {n j t : ℕ} {k : Fin 3} {E B : Type}

def surviving (U : Finset (Sample n j)) (t : ℕ) (C S : Finset (Fin n)) :=
  U.filter fun d => surviveSet t C d = S

theorem pay_survivors (R : Sample n j → E → Prop) (cost : E → ℚ)
    (U : Finset (Sample n j)) (t : ℕ) (C : Finset (Fin n)) (w : ℚ) (v : Finset (Fin n) → ℚ)
    (part : ∀ S ⊆ C, Pays R cost (surviving U t C S) (w * (v S / 2^C.card))) :
    Pays R cost U (w * ((∑ S ∈ C.powerset, v S) / 2^C.card)) := by
  rw [Finset.sum_div,mul_sum]
  apply Pays.sum C.powerset (surviving U t C)
  · intro d m
    exact ⟨_,mem_powerset.mpr (filter_subset _ _),mem_filter.mpr ⟨m,rfl⟩⟩
  · exact fun S s => part S (mem_powerset.mp s)

end Ranked
end StopCover
end
noncomputable section
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
set_option maxHeartbeats 2400000
namespace StopCover
namespace Ranked
open CensusDp
variable {n j t : ℕ} {k : Fin 3} {E B : Type}

theorem pay_modes (R : Sample n j → E → Prop) (cost : E → ℚ)
    (U : Finset (Sample n j)) (b : Node n j) (x : Ticket) (y : Bucket n)
    (ht : t < 46) (shape : Shape k t b x y) (rebate : Bool)
    (v : Finset (Fin n) → ℕ → ℚ)
    (single : b.pair = none → ∀ S ⊆ b.live, ∀ c,
      Pays R cost ((surviving U t b.live S).filter (turnsAt t b.live c (liveBits S c)))
        (boxMass (fixedTurn b.cell.target t c) (fixLanes b.cell.lane t b.live (liveBits S c)) *
          v S 0))
    (paired : ∀ q, b.pair = some q → ∀ S ⊆ b.live, ∀ s : Bool × Bool × Bool,
      let a := Event.turn x (t-1)
      let L := insert (q a) (insert (q (!a)) b.live)
      let f := pairBits S (q a) (q (!a)) s
      Pays R cost ((surviving U t b.live S).filter (turnsAt t L s.1 f))
        (boxMass (fixedTurn b.cell.target t s.1) (fixLanes b.cell.lane t L f) *
          pairCost a rebate (fun m => v S m.val) s.1 s.2.1 s.2.2)) :
    Pays R cost U (boxMass b.cell.target b.cell.lane *
      ((∑ S ∈ b.live.powerset, modeSum b.history.pending rebate (v S)) / 2^b.live.card)) := by
  refine pay_survivors R cost U t b.live _ (fun S => modeSum b.history.pending rebate (v S)) ?_
  intro S sub
  have surv : ∀ d ∈ surviving U t b.live S, surviveSet t b.live d = S :=
    fun _ m => (mem_filter.mp m).2
  rw [shape.pend]
  cases pair : b.pair with
  | none =>
    change Pays _ _ _ (_ * (modeSum false _ _ / _))
    rw [←mode_mean false,if_neg (by decide)]
    exact pay_single R cost _ _ _ x y ht b.live S shape.target surv
      (fun i hi => shape.lanes i (mem_union.mpr (.inl hi))) _ (single pair S sub)
  | some q =>
    let a := Event.turn x (t-1)
    obtain ⟨ne,off⟩ := shape.pair q pair
    have diff : q a ≠ q (!a) := by cases a; exact ne; exact ne.symm
    refine pay_pair R cost _ _ _ x y ht b.live S shape.target surv _ _ diff
      (off a) (off (!a)) ?_ a rebate (v S) (paired q pair S sub)
    intro i hi
    apply shape.lanes
    rw [pair,ordered_set q a]
    simp only [mem_insert,mem_union,mem_singleton] at hi ⊢
    tauto

end Ranked
end StopCover
end
noncomputable section
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
set_option maxHeartbeats 2400000
namespace StopCover
namespace Ranked
variable {n j : ℕ} {k : Fin 3} {x : Ticket} {y : Bucket n}
variable {a : Schedule n j} {r : Fin n → ℕ}
open CensusDp

structure TurnSlice (n : ℕ) where
  survivors : Finset (Fin n)
  joinedSet : Finset (Fin n)
  mode : ℕ
  site : Site
  turn : Bool
  bits : Fin n → Bool
  factor : ℚ

variable (t : ℕ) (b : Node n j) (s : TurnSlice n)

def activeSet (b : Node n j) := b.live ∪ pairSet b.pair

def TurnSlice.target := fixedTurn b.cell.target t s.turn

def TurnSlice.lane := fixLanes b.cell.lane t (activeSet b) s.bits

def TurnSlice.accepts (d : Sample n j) :=
  surviveSet t b.live d = s.survivors ∧ turnsAt t (activeSet b) s.turn s.bits d

def TurnSlice.mass := boxMass (s.target t b) (s.lane t b)

def paidMode (rebate : Bool) (d : Sample n j) :=
  (b.pair = none ∧ s.mode = 0 ∧ s.joinedSet = ∅ ∧ s.factor = 1) ∨
  ∃ q, b.pair = some q ∧
    let a := Event.turn d.1 (t-1)
    let v := Event.turn (d.2.1 (q a)) t
    let w := Event.turn (d.2.1 (q (!a))) t
    s.mode = (outcome a s.turn v).val ∧ s.joinedSet = pendingJoin q a s.turn v ∧
      s.factor = (paidPair a rebate s.turn v w : ℚ)

def coherent (k : Fin 3) (rebate : Bool) :=
  0 ≤ s.factor ∧ ∀ d : Sample n j, withinCell t b.cell d → s.accepts t b d →
    (Event.path k d.1).site t = s.site ∧ paidMode t b s rebate d

theorem slice_inside (d : Sample n j) (m : withinCell t b.cell d) (h : s.accepts t b d) :
    inside (s.target t b) (s.lane t b) d.1 d.2.1 := by
  refine ⟨⟨m.1.1,h.2.1⟩,?_⟩
  intro i
  unfold TurnSlice.lane fixLanes
  split
  next hi => exact ⟨m.1.2 i,h.2.2 i hi⟩
  next => exact m.1.2 i

theorem slice_off (i : Fin n) (off : i ∉ activeSet b) : s.lane t b i = b.cell.lane i :=
  if_neg off

end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
