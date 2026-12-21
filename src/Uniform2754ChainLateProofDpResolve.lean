import Uniform2754ChainLateProofDpPayTurns
import Uniform2754ChainLateProofDpModes
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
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

#print axioms pay_single
#print axioms pay_pair
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
