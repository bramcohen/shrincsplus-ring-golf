import RootSamplingGate
namespace Short2755.Primary.Grid.Join.CoverageSplit.RootInput.Scan
open ShrincsGolfCandidate.CodeW Finset Placement.Decode
open scoped Classical
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 2500

variable {S : Type}
structure Plan (S : Type) where
  carry : S → Location → Residue
  keep : S → Location → Bool
  next : S → Digest → S

section
variable {A D L X : Type} (e : A ↪ D) (label : A ≃ L × X) (test : L → Bool)
-- After a rejected answer the whole rejected digest is available to the update.
-- An absorbing reject state suffices for early termination.
def decideAt (d : D) : Option A :=
  if h : ∃ a, e a = d then
    if test (label h.choose).1 then some h.choose else none
  else none

theorem abstractStep [Fintype A] [Fintype D] [Fintype L] [Fintype X] [Nonempty A] [Nonempty D] [Nonempty L] [Nonempty X] (g : L → X → ℚ)
    (rest : D → ℚ) :
    umean D (fun d => match decideAt e label test d with
      | some a => g (label a).1 (label a).2
      | none => rest d) =
    umean D (fun d => match decideAt e label test d with
      | some a => umean X (g (label a).1)
      | none => rest d) := by
  let H := fun (l : L) (x : X) =>
    if test l then g l x - umean X (g l) else 0
  have z : umean A (fun a => H (label a).1 (label a).2) = 0 := by
    rw [average label (fun v => H v.1 v.2),umean_prod]
    have hz (l : L) : umean X (H l) = 0 := by
      unfold H
      split
      · unfold umean
        rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_div_cancel₀ _ (by positivity),sub_self,zero_div]
      · exact umean_const _ _
    rw [show (fun a : L => umean X (fun b => H a b)) = (fun _ => 0) from funext hz]
    exact umean_const _ _
  have q := single e (fun a => H (label a).1 (label a).2) 0
  rw [z,mul_zero,mul_zero,add_zero] at q
  apply sub_eq_zero.mp
  apply Eq.trans _ q
  unfold umean
  rw [←sub_div,←sum_sub_distrib]
  apply congrArg (fun x : ℚ => x / Fintype.card D)
  apply sum_congr rfl
  intro d _
  by_cases h : ∃ a, e a = d
  · simp only [decideAt,readAt,dif_pos h]
    by_cases w : test (label h.choose).1 = true <;> simp [w,H,umean]
  · simp only [decideAt,readAt,dif_neg h,sub_self]
end

namespace Arbitrary
variable {A D L X : Type} (e : S → A ↪ D) (label : A ≃ L × X)
    (test : S → L → Bool) (advance : S → D → S)
def pick (s : S) := decideAt (e s) label (test s)

def run (g : S → L → X → ℚ) :
    (n : ℕ) → S → (Fin n → D) → ℚ
  | 0, _, _ => 0
  | n+1, s, ts =>
    match pick e label test s (ts 0) with
    | some a => g s (label a).1 (label a).2
    | none => run g n (advance s (ts 0)) (fun i => ts i.succ)

variable [Fintype X]
def averageAt (g : S → L → X → ℚ) (s : S) (l : L) (_ : X) :=
  umean X (g s l)

variable [Fintype A] [Fintype D] [Fintype L] [Nonempty A] [Nonempty D] [Nonempty L] [Nonempty X]
theorem marginal (g : S → L → X → ℚ) (n : ℕ) (s : S) :
    umean (Fin n → D) (run e label test advance g n s) =
      umean (Fin n → D) (run e label test advance (averageAt g) n s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    let E := Fin.consEquiv (fun _ : Fin (n+1) => D)
    rw [← average E,← average E (run e label test advance (averageAt g) _ _),umean_prod,umean_prod]
    have aux (f : S → L → X → ℚ) (d : D) :
        umean (Fin n → D) (fun t => run e label test advance f (n+1) s (E (d,t))) =
          match pick e label test s d with
          | some a => f s (label a).1 (label a).2
          | none => umean (Fin n → D) (run e label test advance f n (advance s d)) := by
      simp only [run,E,Fin.consEquiv,Equiv.coe_fn_mk,Fin.cons_zero,Fin.cons_succ]
      cases pick e label test s d <;> simp only [umean_const]
    simp_rw [aux,ih]
    exact abstractStep (e s) label (test s) (g s)
      (fun d => umean (Fin n → D) (run e label test advance (averageAt g) n (advance s d)))

end Arbitrary

abbrev run (p : Plan S) := Arbitrary.run (fun s => gate (p.carry s)) acceptSplit p.keep p.next
abbrev averageAt (g : S → Location → Draw → ℚ) := Arbitrary.averageAt g

theorem marginal (p : Plan S) (g : S → Location → Draw → ℚ) (n : ℕ) (s : S) :
    umean (Fin n → Digest) (run p g n s) =
      umean (Fin n → Digest) (run p (averageAt g) n s) := by
  let _ : Nonempty Location := ⟨⟨0,by decide⟩⟩
  let _ : Nonempty Fiber := ⟨⟨⟨0,by decide⟩,⟨0,by decide⟩⟩⟩
  let _ : Nonempty Accepted := ⟨acceptSplit.symm (⟨0, by decide⟩,Classical.arbitrary Draw)⟩
  exact Arbitrary.marginal (fun s => gate (p.carry s)) acceptSplit p.keep p.next g n s

#print axioms marginal
end
end Short2755.Primary.Grid.Join.CoverageSplit.RootInput.Scan

namespace Short2755.Primary.Grid.Join.CoverageSplit.RootInput.Scan
open ShrincsGolfCandidate.CodeW Finset Placement.Decode
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 7000

variable {S : Type} (p : Plan S) (commit : S → Location → S) (fuel : ℕ)
namespace Arbitrary
variable {A D L X : Type} (e : S → A ↪ D) (label : A ≃ L × X)
    (test : S → L → Bool) (advance : S → D → S)
theorem linear (g : S → L → X → ℚ) (r : ℚ)
    (n : ℕ) (s : S) (ts : Fin n → D) :
    run e label test advance (fun st l x => g st l x * r) n s ts = run e label test advance g n s ts * r := by
  induction n generalizing s with
  | zero => simp [run]
  | succ n ih =>
    rw [run,run]
    cases pick e label test s (ts 0) with
    | none => exact ih _ _
    | some a => rfl

end Arbitrary

def one (s : S) (g : S → Draw → ℚ) :=
  umean (Fin fuel → Digest) (run p (fun st l => g (commit st l)) fuel s)

theorem product (s : S) (h : S → ℚ) (f : Draw → ℚ) :
    one p commit fuel s (fun st x => h st * f x) =
    one p commit fuel s (fun st _ => h st) * umean Draw f := by
  unfold one
  rw [marginal,←umean_mul_right]
  apply umean_congr
  intro ts
  have eq : averageAt (fun st l x => h (commit st l) * f x) =
      (fun st l _ => h (commit st l) * umean Draw f) := by
    funext st l x
    exact umean_mul_left (h (commit st l)) f
  rw [eq]
  exact Arbitrary.linear (fun s => gate (p.carry s)) acceptSplit p.keep p.next (fun st l _ => h (commit st l)) _ _ _ _

-- The next invocation may depend on the selected location and pre-hit state.
-- It may use fresh random input, but no selected Draw field enters the state.
def many : (q : ℕ) → S → (S → (Fin q → Draw) → ℚ) → ℚ
  | 0, s, g => g s Fin.elim0
  | q+1, s, g => one p commit fuel s (fun u x =>
      many q u (fun v xs => g v (Fin.cons x xs)))

theorem separated (q : ℕ) (s : S) (h : S → ℚ) (f : (Fin q → Draw) → ℚ) :
    many p commit fuel q s (fun st xs => h st * f xs) =
    many p commit fuel q s (fun st _ => h st) * umean (Fin q → Draw) f := by
  induction q generalizing s with
  | zero =>
    have e : f = fun _ => f Fin.elim0 := by
      funext x
      exact congrArg f (Subsingleton.elim _ _)
    rw [e,umean_const]
    rfl
  | succ q ih =>
    have e (u : S) (x : Draw) :
        many p commit fuel q u (fun v xs => h v * f (Fin.cons x xs)) =
          many p commit fuel q u (fun v _ => h v) *
            umean (Fin q → Draw) (fun xs => f (Fin.cons x xs)) := ih _ _
    rw [many,many]
    simp_rw [e]
    rw [←average (Fin.consEquiv (fun _ : Fin (q+1) => Draw)) f,umean_prod]
    exact product p commit fuel s (fun u => many p commit fuel q u (fun v _ => h v))
      (fun x => umean (Fin q → Draw) (fun xs => f (Fin.cons x xs)))

theorem conditional (q : ℕ) (s : S) (h : S → ℚ)
    (ok : many p commit fuel q s (fun st _ => h st) ≠ 0)
    (U : ℕ) (f : (Fin q → Choice) → ℚ) :
    many p commit fuel q s (fun st xs => h st * f (fun i => unpack U (xs i))) /
      many p commit fuel q s (fun st _ => h st) =
      umean (Fin q → Choice) f := by
  rw [separated p commit fuel q s h (fun xs => f (fun i => unpack U (xs i))),
      mul_div_cancel_left₀ _ ok,RootInput.helpers]

#print axioms separated
#print axioms conditional
end
end Short2755.Primary.Grid.Join.CoverageSplit.RootInput.Scan

namespace Short2755.Primary.Grid.Join.CoverageSplit.RootInput.Scan
open ShrincsGolfCandidate.CodeW Finset Placement.Decode Ledger Windows
open _root_.Short2755.Primary.Grid.Join.Measure
noncomputable section
set_option maxHeartbeats 500000

-- A scan and a final state weight per active cell. An indicator can select a
-- state event such as all accepted samples visiting the specified position.
structure Experiment (S : Type) (i : Fin 31) where
  plan : Plan S
  commit : S → Location → S
  fuel : ℕ
  initial : S
  weight : S → ℚ
  nonempty : many plan commit fuel (load i) initial (fun st _ => weight st) ≠ 0

variable {S : Type}
def value (i : Fin 31) (e : Experiment S i) (g : ℚ → ℚ) :=
  many e.plan e.commit e.fuel (load i) e.initial
    (fun st xs => e.weight st * g (source i xs)) /
  many e.plan e.commit e.fuel (load i) e.initial (fun st _ => e.weight st)

theorem cell (i : Fin 31) (e : Experiment S i) (g : ℚ → ℚ) :
    value i e g = umean (Hist i) (fun H => g (obs i H)) := by
  unfold value
  rw [separated e.plan e.commit e.fuel (load i) e.initial e.weight (fun xs => g (source i xs)),
    mul_div_cancel_left₀ _ e.nonempty,historyObs]

theorem rows (w : Row) (e : ∀ i, Experiment S i) (g : ℚ → ℚ) :
    (∑ i, Cells.weight w i * value i (e i) g) = Ledger.total w g := by
  simp_rw [cell]
  rfl

-- Consecutive salts are distinct even when the 92-bit counter wraps.
def salt (r : Fin (2^92)) (i : Fin (2^26)) : Fin (2^92) :=
  r + ⟨i.val,i.isLt.trans (by decide)⟩
theorem uniqueSalt (r : Fin (2^92)) : Function.Injective (salt r) := by
  intro i j h
  unfold salt at h
  exact Fin.ext (congrArg (@Fin.val (2^92)) (add_left_cancel h))
#print axioms rows
#print axioms uniqueSalt
end
end Short2755.Primary.Grid.Join.CoverageSplit.RootInput.Scan
