import Uniform2754ChainWarmProofMini
import Uniform2754ChainWarmProofMenuPack
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open Wide.History2754.Draws Signed
open scoped Classical
open Polynomial
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
section
namespace MenuDP
namespace BatchMenu
namespace Scalar
variable (L R : ℕ) (v : ℕ → Ticket) (V : ℕ → ℕ → Ticket) (rule : Recipe) (w : Stream)

/-- Pattern matching forces the kernel to evaluate arithmetic arguments
before the recursive call, so equal residual problems share a cache key. -/
def via (n : ℕ) (f : ℕ → ℕ) :=
  match n with
  | 0 => f 0
  | i+1 => f (i+1)

theorem viaEq (n : ℕ) (f : ℕ → ℕ) : via n f = f n := by cases n <;> rfl

abbrev Table := ℕ → ℕ → ℕ → ℕ

def canonical (f : Table) (h k n : ℕ) :=
  via h fun i => via k fun j => via n fun b => f i j b

theorem canonicalEq (f : Table) : canonical f = f := by
  funext h k n
  simp only [canonical,viaEq]

def fee (t : Ticket) := t.a+t.b*R+(t.c+t.d*R)*R^(L+1)

def jump (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0,n => f n
  | _+1,0 => 0
  | m+1,n+1 => fee L R (v n) * jump f m n

theorem jumpEq (x : Stream) (m n : ℕ) :
    jump L R v (fun b => x b R) m n = repeatPass (transfer L v) x m n R := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih =>
    cases n with
    | zero => rfl
    | succ n => rw [jump,repeatPass,transfer,ih];rfl

def step (f : Table) (h k n : ℕ) : ℕ :=
  if k=0 then w n R else
    match rule.quote h k with
    | .stop => w n R
    | .draw => ∑ i ∈ rule.bands h,
        roundUp 1 (min i k) k * jump L R (V i) (f h (k-i)) 1 n
    | .split c =>
      if k ≤ c*h then
        ∑ m ∈ range (c+1),roundUp m 1 m.factorial *
          jump L R (V h) (if k ≤ m*h then (fun b => w b R) else f (rule.down h) (k-m*h)) m n
      else w n R

def table : ℕ → Table
  | 0 => fun _ _ n => w n R
  | d+1 => step L R V rule w (canonical (table d))

theorem tableEq (d h k n : ℕ) :
    table L R V rule w d h k n =
      programWord rule (fun i => transfer L (V i)) w d h k n R := by
  induction d generalizing h k n with
  | zero => rfl
  | succ d ih =>
    have z (i j : ℕ) : table L R V rule w d i j =
        (fun b => programWord rule (fun i => transfer L (V i)) w d i j b R) := funext (ih i j)
    rw [table,canonicalEq,programWord,step]
    by_cases hk : k=0
    · simp [hk]
    simp only [if_neg hk]
    cases e : rule.quote h k with
    | stop => rfl
    | draw =>
      simp only [Finset.sum_apply,times,z,jumpEq,repeatPass]
    | split c =>
      by_cases hc : k ≤ c*h
      · simp only [if_pos hc,Finset.sum_apply,times]
        apply sum_congr rfl
        intro m _
        by_cases hm : k ≤ m*h
        · simp only [if_pos hm,jumpEq]
        simp only [if_neg hm,z,jumpEq]
      simp only [if_neg hc]
end Scalar
end BatchMenu
end MenuDP
end

namespace MenuDP
namespace BatchMenu
namespace Scalar
namespace Direct
theorem viaMini (n : ℕ) (f : ℕ → ℕ) : WarmMini.via n f = f n := by cases n <;> rfl

theorem factEq (n : ℕ) : WarmMini.fact n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [WarmMini.fact,ih,Nat.factorial_succ]

theorem splitEq (h k n v : ℕ) (lower : WarmMini.Row) (c : ℕ) :
    WarmMini.split h k n v lower c =
      ∑ m ∈ range (c+1),roundUp m 1 m.factorial * v^m * lower (n-m) (k-m*h) := by
  induction c with
  | zero => simp [WarmMini.split,viaMini,roundUp]
  | succ c ih =>
    rw [sum_range_succ,WarmMini.split,ih]
    simp only [viaMini,factEq,roundUp, mul_one]
    rfl

theorem rowEq (z h a : ℕ) (M : WarmMini.Draw) (lower : WarmMini.Row) (n k : ℕ) :
    WarmMini.row z h a M lower n k =
      WarmMini.body z h a M lower n (WarmMini.row z h a M lower (n-1)) k := by
  cases n with
  | zero => rw [WarmMini.row];simp [WarmMini.body]
  | succ n => rfl

variable {L R : ℕ} {V : ℕ → ℕ → Ticket} {T : Recipe} {w : Stream}
def Realize (L R : ℕ) (V : ℕ → ℕ → Ticket) (T : Recipe) (w : Stream)
    (h : ℕ) (out : WarmMini.Row) := ∀ d k n, h+n < d → table L R V T w d h k n = out n k

theorem jumpClosed (t : ℕ → Ticket) (a : ℕ)
    (ht : ∀ b,fee L R (t b) = a) (f : ℕ → ℕ) (m n : ℕ) :
    jump L R t f m n = if m ≤ n then a^m * f (n-m) else 0 := by
  induction m generalizing n with
  | zero => simp [jump]
  | succ m ih =>
    cases n with
    | zero => simp [jump]
    | succ n =>
      rw [jump,ih,ht]
      simp only [Nat.succ_le_succ_iff,Nat.succ_sub_succ_eq_sub]
      split <;> ring

theorem splitBridge {h k a d n : ℕ} (hd : h+n ≤ d)
    (down : T.down h < h)
    (ht : ∀ b,fee L R (V h b) = a)
    {lower : WarmMini.Row} (before : Realize L R V T w (T.down h) lower) :
    (∑ m ∈ range ((k+h-1)/h+1),roundUp m 1 m.factorial *
          jump L R (V h) (if k ≤ m*h then (fun b => w b R)
            else table L R V T w d (T.down h) (k-m*h)) m n) =
      WarmMini.split h k n a lower (min n ((k+h-1)/h)) := by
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

def mode (z h k : ℕ) : Move :=
  let i := (z >>> (2*(k-1))) % 4
  if i=1 then .draw else if i=2 then .split ((k+h-1)/h) else .stop

theorem realizeRow {z h a : ℕ} {M : WarmMini.Draw} {lower : WarmMini.Row}
    (hh : 0 < h) (down : T.down h < h)
    (hw : ∀ m,w m R = WarmMini.unit m 0)
    (ht : ∀ b,fee L R (V h b) = a)
    (hq : ∀ k,T.quote h k = mode z h k)
    (hm : ∀ b k (g : ℕ → ℕ),M g k =
      ∑ i ∈ T.bands h,WarmMini.draw i k (fee L R (V i b)) g)
    (before : Realize L R V T w (T.down h) lower) :
    Realize L R V T w h (WarmMini.row z h a M lower) := by
  intro d k n hd
  induction d generalizing n k with
  | zero => omega
  | succ d ih =>
    rw [table,canonicalEq,rowEq]
    unfold step WarmMini.body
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
end Direct
end Scalar
end BatchMenu
end MenuDP
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow
