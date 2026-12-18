import Uniform2754CallsPairs
import Uniform2754CallsSearch

/-! Use the checked shortage budget once. One finished value per entry
belongs to the independent tape. Seven intermediate degrees per private
entry remain available for the comparison with shared unary addresses. -/
namespace Uniform2754.Calls
open Finset ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Uniform2754.Shortage
noncomputable section
open scoped Classical

def assembled : ℕ → List (ℕ × ℕ) → Shp
  | n, [] => .tip n
  | n, (b,m)::xs => .join b n (assembled m xs) (assembled m xs)

theorem assembled_cap (n : ℕ) (xs : List (ℕ × ℕ)) : (assembled n xs).cap = n := by
  cases xs <;> rfl

def countPairs (weight : ℕ → ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (b,m)::xs => 2 * (weight b * (m * (m-1) / 2) + countPairs weight xs)

def ends := countPairs (fun _ => 1)
def inner := countPairs (fun b => if b = 0 then 7 else 0)

theorem pair_split (xs : List (ℕ × ℕ)) : pairs xs = ends xs + inner xs := by
  unfold ends inner
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨b,m⟩
    rw [pairs,countPairs,countPairs,ih]
    split <;> omega

theorem bill_split (xs : List (ℕ × ℕ)) (n : ℕ) :
    endpointBill (1/2^126) (assembled n xs) =
      loss n xs + (ends xs : ℝ) / 2^126 := by
  unfold ends
  induction xs generalizing n with
  | nil => simp [assembled,endpointBill,loss,countPairs]
  | cons x xs ih =>
    rcases x with ⟨b,m⟩
    rw [assembled,endpointBill,assembled_cap,ih,loss,countPairs,short]
    push_cast
    ring

def spec : ℕ → List (ℕ × ℕ) → Prop
  | n, [] => 0 < n
  | n, (b,m)::xs => 0 < n ∧ b ≤ 9 ∧ 0 < m ∧ spec m xs

instance (n : ℕ) (xs : List (ℕ × ℕ)) : Decidable (spec n xs) := by
  induction xs generalizing n with
  | nil => rw [spec]; infer_instance
  | cons x xs ih =>
    rcases x with ⟨b,m⟩
    rw [spec]
    letI := ih m
    infer_instance

theorem spec_ok (w : Width) :
    shape w = assembled 722181 (profile w.owners) ∧ spec 722181 (profile w.owners) := by
  cases w <;> exact ⟨rfl, by decide +kernel⟩

variable {N V : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V]
    (π : V → N) (res : ∀ b, N → Fin (2^b))
    (bal : ∀ b ≤ 9, Bal fun v => res b (π v))

include bal in
omit [Fintype N] [DecidableEq N] [DecidableEq V] in
theorem wellFormed (xs : List (ℕ × ℕ)) (n : ℕ) (hs : spec n xs) :
    (assembled n xs).WF ∧ BalAt π res (assembled n xs) := by
  induction xs generalizing n with
  | nil => exact ⟨trivial,trivial⟩
  | cons x xs ih =>
    rcases x with ⟨b,m⟩
    rw [spec] at hs
    obtain ⟨hn,hb,hm,h⟩ := hs
    obtain ⟨wf,ba⟩ := ih m h
    rw [assembled,Shp.WF,BalAt,assembled_cap]
    exact ⟨⟨hn,hm,rfl,wf,wf⟩,bal b hb,ba,ba⟩

def internalBudget (w : Width) := (inner (profile w.owners) : ℝ) / 2^126

theorem counts :
    (ends (profile 16),inner (profile 16)) = (112826290,71680) ∧
    (ends (profile 32),inner (profile 32)) = (111200802,69888) ∧
    (ends (profile 64),inner (profile 64)) = (111521538,112000) := by decide +kernel

variable [Nonempty V]
include bal in
theorem independent (w : Width)
    (atom : ∀ y, (#{v | π v = y} : ℝ) ≤ (1/2^126) * Fintype.card V) :
    pr (fun o : Orc N V (shape w) => ¬ Goodn π res (shape w) o) +
      internalBudget w ≤ bill w.owners := by
  obtain ⟨e,hs⟩ := spec_ok w
  obtain ⟨wf,ba⟩ := wellFormed π res bal _ _ hs
  rw [e]
  refine (add_le_add (endpoint_loss π _ (by positivity) atom res _ wf ba) le_rfl).trans ?_
  rw [bill_split,bill,pair_split,internalBudget,Nat.cast_add,add_div,add_assoc]

#print axioms counts
#print axioms independent
end
end Uniform2754.Calls
