import Uniform2754ChainWarmProofCompile

namespace WarmMini.General
abbrev Draw := Nat → (Nat → Nat) → Nat → Nat

def scale (fee : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | m+1, n => fee (n-1) * scale fee m (n-1)

def split (h k n : Nat) (fee : Nat → Nat) (lower : Row) : Nat → Nat
  | 0 => via n fun i => via k (lower i)
  | m+1 =>
    let i := m+1
    split h k n fee lower m + ((coeff^i+fact i-1)/fact i)*scale fee i n*
      (via (n-i) fun p => via (k-i*h) (lower p))

def body (code h : Nat) (fee start : Nat → Nat) (reduceRow : Draw)
    (lower : Row) (n : Nat) (prev : Nat → Nat) (k : Nat) :=
  if k=0 then start n else
    let op := (code >>> (2*(k-1))) % 4
    if op=1 then (if n=0 then 0 else reduceRow (n-1) prev k) else
    if op=2 then split h k n fee lower (min n ((k+h-1)/h)) else start n

def row (code h : Nat) (fee start : Nat → Nat) (reduceRow : Draw) (lower : Row) : Row
  | 0 => body code h fee start reduceRow lower 0 (fun _ => 0)
  | i+1 => body code h fee start reduceRow lower (i+1) (row code h fee start reduceRow lower i)

end WarmMini.General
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
namespace BatchMenu
namespace Scalar
namespace Direct
namespace General
theorem splitEq (h k n : ℕ) (v : ℕ → ℕ) (lower : WarmMini.Row) (c : ℕ) :
    WarmMini.General.split h k n v lower c =
      ∑ m ∈ range (c+1),roundUp m 1 m.factorial * WarmMini.General.scale v m n * lower (n-m) (k-m*h) := by
  induction c with
  | zero => simp [WarmMini.General.split,viaMini,roundUp,WarmMini.General.scale]
  | succ c ih =>
    rw [sum_range_succ,WarmMini.General.split,ih]
    simp only [viaMini,factEq,roundUp, mul_one]
    rfl

theorem rowEq (z h : ℕ) (a start : ℕ → ℕ) (M : WarmMini.General.Draw) (lower : WarmMini.Row) (n k : ℕ) :
    WarmMini.General.row z h a start M lower n k =
      WarmMini.General.body z h a start M lower n (WarmMini.General.row z h a start M lower (n-1)) k := by
  cases n with
  | zero => rw [WarmMini.General.row];simp [WarmMini.General.body]
  | succ n => rfl

variable {L R : ℕ} {V : ℕ → ℕ → Ticket} {T : Recipe} {w : Stream}
theorem jumpClosed (t : ℕ → Ticket) (a : ℕ → ℕ)
    (ht : ∀ b,fee L R (t b) = a b) (f : ℕ → ℕ) (m n : ℕ) :
    jump L R t f m n = if m ≤ n then WarmMini.General.scale a m n * f (n-m) else 0 := by
  induction m generalizing n with
  | zero => simp [jump,WarmMini.General.scale]
  | succ m ih =>
    cases n with
    | zero => simp [jump,WarmMini.General.scale]
    | succ n =>
      rw [jump,ih,ht]
      simp only [Nat.succ_le_succ_iff,Nat.succ_sub_succ_eq_sub]
      rw [WarmMini.General.scale,Nat.add_sub_cancel];split <;> ring

theorem splitBridge {h k d n : ℕ} {a : ℕ → ℕ} (hd : h+n ≤ d)
    (down : T.down h < h)
    (ht : ∀ b,fee L R (V h b) = a b)
    {lower : WarmMini.Row} (before : Realize L R V T w (T.down h) lower) :
    (∑ m ∈ range ((k+h-1)/h+1),roundUp m 1 m.factorial *
          jump L R (V h) (if k ≤ m*h then (fun b => w b R)
            else table L R V T w d (T.down h) (k-m*h)) m n) =
      WarmMini.General.split h k n a lower (min n ((k+h-1)/h)) := by
  rw [splitEq]
  rw [← Finset.sum_subset (s₁:=range (min n ((k+h-1)/h)+1))
      (s₂:=range ((k+h-1)/h+1)) (range_mono (by omega)) (f:=fun m =>
        roundUp m 1 m.factorial * jump L R (V h) (if k ≤ m*h then (fun b => w b R)
            else table L R V T w d (T.down h) (k-m*h)) m n) ?_]
  · apply sum_congr rfl
    intro m hm
    have mn : m ≤ n := by rw [mem_range] at hm;omega
    rw [jumpClosed _ _ ht,if_pos mn,←mul_assoc]
    by_cases e : k ≤ m*h
    · simp only [if_pos e,Nat.sub_eq_zero_of_le e]
      have eq := before d 0 (n-m) (by omega)
      cases d with
      | zero => omega
      | succ d =>
        rw [table,step,if_pos rfl] at eq
        rw [eq]
    rw [if_neg e,before _ _ _ (by omega)]
  intro m hm hn
  rw [mem_range] at hm hn
  rw [jumpClosed _ _ ht,if_neg (by omega),mul_zero]

#print axioms splitBridge

theorem realizeRow {z h : ℕ} {a start : ℕ → ℕ} {M : WarmMini.General.Draw} {lower : WarmMini.Row}
    (hh : 0 < h) (down : T.down h < h)
    (hw : ∀ m,w m R = start m)
    (ht : ∀ b,fee L R (V h b) = a b)
    (hq : ∀ k,T.quote h k = mode z h k)
    (hm : ∀ b k (g : ℕ → ℕ),M b g k =
      ∑ i ∈ T.bands h,WarmMini.draw i k (fee L R (V i b)) g)
    (before : Realize L R V T w (T.down h) lower) :
    Realize L R V T w h (WarmMini.General.row z h a start M lower) := by
  intro d k n hd
  induction d generalizing n k with
  | zero => omega
  | succ d ih =>
    rw [table,canonicalEq,rowEq]
    unfold step WarmMini.General.body
    by_cases hk : k=0
    · simp only [if_pos hk,hw]
    simp only [if_neg hk,hq,mode]
    by_cases h1 : (z >>> (2*(k-1))) % 4=1
    · simp only [if_pos h1]
      cases n with
      | zero => simp [jump]
      | succ n =>
        simp only [Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,hm n]
        apply sum_congr rfl
        intro i _
        rw [jump,jump,ih _ _ (by omega)]
        simp only [WarmMini.draw,viaMini,roundUp,pow_one]
        rfl
    simp only [if_neg h1]
    by_cases h2 : (z >>> (2*(k-1))) % 4=2
    · simp only [if_pos h2]
      have le : k ≤ (k+h-1)/h*h := by
        have e := Nat.mod_add_div (k+h-1) h
        have r := Nat.mod_lt (k+h-1) hh
        rw [Nat.mul_comm]
        omega
      rw [if_pos le]
      exact splitBridge (by omega) down ht before
    simp only [if_neg h2,hw]

#print axioms realizeRow
