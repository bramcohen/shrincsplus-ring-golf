import Uniform2754ChainRimBake
import Uniform2754ChainRimScale
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open Wide.History2754.Draws Signed
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000


open Polynomial





namespace MenuDP



abbrev Tickets := ℕ → ℕ → ℕ → ℕ
def factor (n s : ℕ) : ℚ := (1024 * (precision:ℚ))^n * 2048^s

def Pays (q a : ℕ) (X : Cube) (Y : Tickets) :=
  ∀ n ≤ q, ∀ s j, |X n s j| * factor n s ≤ (Y n s j : ℚ) * precision ^ a

theorem powOk : 0 < (precision : ℚ) := by unfold precision; positivity

theorem factorOk (n s : ℕ) : 0 < factor n s := by
  have := powOk
  unfold factor
  positivity

def chargeN (b : ℕ) (R : Tickets) : Tickets := fun n s j => b * R n s j

theorem payRound {q a : ℕ} {X : Cube} {Y : Tickets} (h : Pays q a X Y)
    (p d : ℕ) (hd : 0<d) :
    Pays q 0 (((p:ℚ)/d) • X) (chargeN (roundUp a p d) Y) := by
  intro n hn s j
  simp only [Pi.smul_apply,smul_eq_mul,abs_mul,
    abs_of_nonneg (show (0:ℚ) ≤ p/d by positivity),chargeN,Nat.cast_mul,pow_zero,mul_one]
  have t := (le_div_iff₀ (pow_pos powOk a)).mp (upper a p d hd)
  rw [mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left (h n hn s j) (by positivity)) ?_
  rw [mul_left_comm,mul_comm (Y n s j:ℚ)]
  exact mul_le_mul_of_nonneg_right t (by positivity)

theorem paySum {I : Type} {q a : ℕ} (U : Finset I) {X : I → Cube} {Y : I → Tickets}
    (h : ∀ i ∈ U, Pays q a (X i) (Y i)) :
    Pays q a (∑ i ∈ U,X i) (∑ i ∈ U,Y i) := by
  intro n hn s j
  simp only [Finset.sum_apply,Nat.cast_sum,sum_mul]
  refine le_trans (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs ..) (factorOk ..).le) ?_
  rw [sum_mul]
  exact sum_le_sum fun i hi => h i hi n hn s j

structure Ticket where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

def Ticket.held (r : Ticket) (w : DuoCost) :=
  |w.1.1| * 1024 ≤ (r.a:ℚ) ∧ |w.1.2| * 1024 ≤ (r.b:ℚ) ∧
  |w.2.1| * (1024*2048) ≤ (r.c:ℚ) ∧ |w.2.2| * (1024*2048) ≤ (r.d:ℚ)

def push (v : ℕ → Ticket) (Y : Tickets) : Tickets
  | 0 => fun _ _ => 0
  | n+1 => fun s j =>
    ((v n).a * Y n s j + if j=0 then 0 else (v n).b * Y n s (j-1)) +
      if s=0 then 0 else
        (v n).c * Y n (s-1) j + if j=0 then 0 else (v n).d * Y n (s-1) (j-1)

theorem singleFee {n s k h : ℕ} {p x : ℚ} {a b : ℕ}
    (hp : |p| * (1024*2048^k) ≤ (a:ℚ))
    (hx : |x| * factor n s ≤ (b:ℚ)*precision^h) :
    |p*x| * factor (n+1) (s+k) ≤ ((a*b:ℕ):ℚ)*precision^(h+1) := by
  have f := mul_le_mul hp hx (mul_nonneg (abs_nonneg _) (factorOk ..).le) (Nat.cast_nonneg _)
  have g := mul_le_mul_of_nonneg_right f powOk.le
  rw [abs_mul,Nat.cast_mul]
  unfold factor at g ⊢
  rw [pow_succ,pow_add,pow_succ]
  calc
    _ = |p| * (1024*2048^k) * (|x| * ((1024 * (precision:ℚ)) ^ n * 2048 ^ s)) * precision := by ring
    _ ≤ ((a:ℚ) * (b * (precision:ℚ)^h)) * precision := g
    _ = _ := by ring

theorem payAdd {x y : ℚ} {p a : ℚ} {u v : ℕ} (ha : 0 ≤ a)
    (hx : |x| * a ≤ (u:ℚ)*p) (hy : |y| * a ≤ (v:ℚ)*p) :
    |x+y| * a ≤ ((u+v:ℕ):ℚ)*p := by
  rw [Nat.cast_add,add_mul]
  refine le_trans (mul_le_mul_of_nonneg_right (abs_add_le ..) ha) ?_
  rw [add_mul]
  exact add_le_add hx hy

theorem payPush {q a : ℕ} {X : Cube} {Y : Tickets} (h : Pays q a X Y)
    {r : ℕ → DuoCost} {v : ℕ → Ticket} (ok : ∀ n < q, (v n).held (r n)) :
    Pays q (a+1) (addTicket r X) (push v Y) := by
  intro n hn s j
  cases n with
  | zero => simp [addTicket,push]
  | succ n =>
    obtain ⟨h0,h1,h2,h3⟩ := ok n hn
    have e : n≤q := by omega
    rw [addTicket,push,addTerm]
    apply payAdd (factorOk ..).le
    · rw [advance]
      apply payAdd (factorOk ..).le
      · exact singleFee (k:=0) (by simpa using h0) (h n e s j)
      by_cases z : j=0
      · simp [z]
      simp only [if_neg z]
      exact singleFee (k:=0) (by simpa using h1) (h n e s (j-1))
    by_cases y : s=0
    · simp [y]
    simp only [if_neg y,advance]
    apply payAdd (factorOk ..).le
    · have t := singleFee (k:=1) (n:=n) (s:=s-1) (p:=(r n).2.1) (a:=(v n).c)
        (by simpa using h2) (h n e (s-1) j)
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ s)] at t
    by_cases z : j=0
    · simp [z]
    simp only [if_neg z]
    have t := singleFee (k:=1) (n:=n) (s:=s-1) (p:=(r n).2.2) (a:=(v n).d)
      (by simpa using h3) (h n e (s-1) (j-1))
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ s)] at t

