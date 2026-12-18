import Uniform2754ChainWarmProofMenuPack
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

#print axioms tableEq
