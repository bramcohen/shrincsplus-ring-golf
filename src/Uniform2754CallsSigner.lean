import Uniform2754CallsHypertree

/-! One attempt with a stopped owner and three upper stages. In a
repeated P1 suffix the first upper tape may be completely determined
before the attempt. -/
namespace Uniform2754.Calls.Hypertree
open Alias29.U2754.Digest (Answer Place)
open Digest (Mark Failure Stage afterOld Plan mode pick width)
open Retry (Attempt)
open Sharp (U allowance)
open Wire (Table Unread Bases payment)
open Wire.Opening (statefulVisit statefulFail)
open Uniform2754.Signing (zC sib signs)
open ShrincsGolfCandidate.Match Finset BigOperators
noncomputable section
open scoped Classical
set_option maxHeartbeats 950000
set_option maxRecDepth 6000

structure VisitData (w : Width) (q : Wire.Place) where
  x : Table → Bases
  request : Table → Request
  extra : Table → ℕ
  upper : Table → Program
  previous : Table → Visit w
  previousFail : Table → Bool
  saved : Table → Tape 0
  available : Unread w q x
  before : Unread w q request
  within : ∀ t, extra t ≤ allowance

def firstStep (calls : ℕ) (fail : Bool) (next : Attempt Stage) : Attempt Stage :=
  if fail then ⟨calls + Alt131.sibC 0,some .owner⟩ else ⟨calls + next.calls,next.retry⟩

namespace VisitData
variable {w : Width} {q : Wire.Place} (v : VisitData w q)

def count (old : Bool) (t : Table) :=
  (if old then v.previous t else statefulVisit w q v.x v.request t).calls + v.extra t
def failed (old : Bool) (t : Table) :=
  if old then v.previousFail t else statefulFail w q v.x v.request t
def path (old : Bool) (t : Table) (y : Path) : Path :=
  if old then (v.saved t,y.2) else y

def attempt (old : Bool) (t : Table) (y : Path) : Attempt Stage :=
  firstStep (v.count old t) (v.failed old t) ((v.upper t).run (v.path old t y))

theorem payment_eq (old : Bool) (t : Table) (y : Path) (u : ℚ) :
    price (v.attempt old t y) u =
      if v.failed old t then R ^ (v.count old t + Alt131.sibC 0) * (u : ℝ)
      else R ^ v.count old t * price ((v.upper t).run (v.path old t y)) u := by
  by_cases h : v.failed old t <;>
    simp [attempt,firstStep,h,price,Attempt.pay,pow_add,mul_assoc]

theorem fresh (t : Table) {u : ℚ} (hu : 0 ≤ u) :
    (𝔼 y, price (v.attempt false t y) u) ≤
      payment (statefulVisit w q v.x v.request t) (v.extra t) (v.failed false t) (upperStages u) u := by
  simp only [payment_eq,payment,path,Bool.false_eq_true,if_false]
  by_cases h : v.failed false t
  · simp [h,count]
  · simp only [if_neg h,←mul_expect,count,Bool.false_eq_true,if_false]
    exact mul_le_mul_of_nonneg_left ((v.upper t).run_le hu)
      (pow_nonneg (zero_le_one.trans rate_one) _)

theorem reused (t : Table) {u : ℚ} (hu : 0 ≤ u) :
    (𝔼 y, price (v.attempt true t y) u) ≤ R ^ v.count true t * (afterOld u : ℝ) := by
  have hr : 0 ≤ R := zero_le_one.trans rate_one
  have ht := (prices hu).2.2.1
  have hp (j : ℕ) (hj : j < 4) : 0 ≤ sib j * u :=
    mul_nonneg (zero_le_one.trans (signs.1 _ hj).2.2.2.1) hu
  have hz := mul_nonneg (zero_le_one.trans (signs.1 1 (by decide)).2.2.1)
    (add_nonneg ht (hp 1 (by decide)))
  change _ ≤ R ^ v.count true t *
    ((zC 1 * (tailPrice u + sib 1 * u) + sib 0 * u : ℚ) : ℝ)
  rw [Rat.cast_add]
  simp only [payment_eq,path,if_true]
  by_cases h : v.failed true t
  · simp only [if_pos h,Fintype.expect_const,pow_add,mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr _)
    refine le_trans ?_ (le_add_of_nonneg_left (Rat.cast_nonneg.mpr hz))
    rw [Rat.cast_mul]
    exact mul_le_mul_of_nonneg_right (row_bound 12 (by decide)) (Rat.cast_nonneg.mpr hu)
  · simp only [if_neg h,←mul_expect]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr _)
    rw [ex_prod]
    simpa only [Fintype.expect_const] using
      ((v.upper t).reuse (v.saved t) hu).trans
        (le_add_of_nonneg_right (Rat.cast_nonneg.mpr (hp 0 (by decide))))

end VisitData

/-- Only the entries below the current failure count can affect a mask.
A skip leaves this journal unchanged. -/
structure State (H : Type) where
  data : H
  entry : ℕ → Failure

namespace State
variable {H : Type} (h : State H)
def past (j : ℕ) := List.ofFn (fun i : Fin j => h.entry i.val)
def record (j : ℕ) (s : Place) (k : Stage) (mem : H) : State H :=
  ⟨mem,Function.update h.entry j ⟨s,k⟩⟩

theorem length (j : ℕ) : (h.past j).length = j := by simp [past]
theorem append (j : ℕ) (s : Place) (k : Stage) (mem : H) :
    (h.record j s k mem).past (j+1) = h.past j ++ [⟨s,k⟩] := by
  rw [past,List.ofFn_succ']
  simp only [record,Fin.val_last,Function.update_self,past,List.concat_eq_append]
  apply congrArg (fun xs : List Failure => xs ++ [(⟨s,k⟩ : Failure)])
  apply congrArg (fun f : Fin j → Failure => List.ofFn f)
  funext i
  exact Function.update_of_ne i.isLt.ne _ _

def attach (j : ℕ) (s : Place) (next : Stage → H) (t : Attempt Stage) : Attempt (State H) :=
  ⟨t.calls,t.retry.map fun k => h.record j s k (next k)⟩

theorem attach_pay (j : ℕ) (s : Place) (next : Stage → H) (t : Attempt Stage) (u : ℚ) :
    (h.attach j s next t).pay (fun _ => u) = price t u := by
  unfold attach price Attempt.pay
  cases t.retry <;> rfl
end State

variable {H : Type}
structure Instructions (H : Type) (addr : Place ↪ Wire.Place) where
  mark : Mark
  task : Answer → (s : Place) → VisitData (width s) (addr s)
  next : Answer → Table → Path → Stage → H

namespace Instructions
variable {addr : Place ↪ Wire.Place} (d : Instructions H addr) (j : ℕ) (h : State H)

def play (a : Answer) (x : Table × Path) : Attempt (State H) :=
  match pick d.mark a with
  | none => ⟨0,none⟩
  | some s =>
    let old := decide (Digest.used (h.past j) s)
    h.attach j s (d.next a x.1 x.2) ((d.task a s).attempt old x.1 x.2)

def plan : Plan (State H) (Table × Path) :=
  ⟨d.mark,h.past j,fun _ => h,d.play j h⟩

theorem per (a : Answer) (s : Place) (e : pick d.mark a = some s) (t : Table) (u : ℚ) :
    (d.plan j h).perTable a u t =
      𝔼 y, price ((d.task a s).attempt (decide (Digest.used (h.past j) s)) t y) u := by
  unfold Plan.perTable
  apply expect_congr rfl
  intro y _
  simp only [plan,play,e,State.attach_pay]

theorem fresh {w : Width} {a : Answer} (e : mode d.mark (h.past j) a = .fresh w)
    {u : ℚ} (hu : 0 ≤ u) : (d.plan j h).Start a w u := by
  obtain ⟨s,g,_,clean,rfl⟩ := (Digest.new_cases d.mark (h.past j) a w).mp e
  let v := d.task a s
  refine ⟨addr s,v.x,v.request,v.extra,(upperStages u : ℝ),v.available,v.before,
    v.within,Rat.cast_nonneg.mpr (prices hu).2.2.2,le_rfl,?_⟩
  intro t
  rw [d.per j h a s g,decide_eq_false clean]
  exact v.fresh t hu

theorem old {a : Answer} (e : mode d.mark (h.past j) a = .old)
    {u : ℚ} (hu : 0 ≤ u) : (d.plan j h).Repeat a u := by
  obtain ⟨s,g,_,used⟩ := (Digest.old_cases d.mark (h.past j) a).mp e
  let v := d.task a s
  refine ⟨width s,v.previous,v.extra,v.within,?_⟩
  intro t
  rw [d.per j h a s g,decide_eq_true used]
  exact v.reused t hu

end Instructions

variable {addr : Place ↪ Wire.Place}

abbrev Policy (H : Type) (addr : Place ↪ Wire.Place) :=
  TopTable → ℕ → ℕ → State H → Instructions H addr

def run (d : Policy H addr) (o : TopTable) (n : ℕ) (h : State H) :=
  Retry.run (fun i j b => ((d o i j b).plan j b).frame) n 0 h

/-- One top construction and salt, followed by any finite number of
frames. The strategy and initial memory may depend on the top. -/
theorem signer (d : Policy H addr) (n : ℕ) (initial : TopTable → State H) :
    (𝔼 o, R ^ topCalls o * R * run d o n (initial o)) < (2:ℝ)^16 := by
  have hr := zero_le_one.trans rate_one
  have hu (j : ℕ) (hj : j < 26) : 0 ≤ U (j+1) :=
    zero_le_one.trans (Sharp.bound.1 _ hj)
  have point (o : TopTable) : run d o n (initial o) ≤ (U 0 : ℝ) := by
    unfold run
    refine Sharp.run_le _ ?_ n 0 (by decide) (initial o)
    intro i j b hj
    let p := d o i j b
    exact (p.plan j b).assemble hj (b.length j)
      (fun _ _ e => p.fresh j b e (hu j hj)) (fun _ e => p.old j b e (hu j hj))
  have hp : 0 ≤ (U 0 : ℝ) :=
    Rat.cast_nonneg.mpr (zero_le_one.trans (Sharp.bound.1 0 (by decide)))
  calc
    _ ≤ 𝔼 o, R ^ topCalls o * R * (U 0 : ℝ) :=
      ex_le_ex fun o => mul_le_mul_of_nonneg_left (point o) (mul_nonneg (pow_nonneg hr _) hr)
    _ = (𝔼 o, R ^ topCalls o) * R * (U 0 : ℝ) := by rw [expect_mul,expect_mul]
    _ ≤ (Signing.z 0 : ℝ) * (Alt131.ZR : ℝ) * (U 0 : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul common_top Alias29.Signing.rate_le hr
        (Rat.cast_nonneg.mpr (zero_le_one.trans signs.2.2.2.2.2.2.2))) hp
    _ < _ := by
      have k : Signing.z 0 * Alt131.ZR * U 0 < 2^16 :=
        Sharp.bound.2.2.2.1.trans Sharp.bound.2.2.2.2
      exact_mod_cast k

#print axioms signer
#print axioms State.append
#print axioms Instructions.fresh
#print axioms Instructions.old
end
end Uniform2754.Calls.Hypertree
