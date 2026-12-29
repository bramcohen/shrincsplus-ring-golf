import SignTargetGuard2752
import Mathlib.Data.Fintype.Sigma

/-! A finite ambient table covering every machine HASH instruction.
See docs/reduction/SignTargetStages2752.md. -/
namespace Alias29.U2752.Signer.Scan.TargetStages.Guard
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry
open Alias29.U2752.MaskClasses (row2752)
open Uniform2752 Uniform2752.GiveUp Uniform2752.GiveUp.Phys
open Uniform2752.Digest (Place)
open Uniform2752.SignRows (Within within_mono)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000

def tableBound (N : ℕ) : Finset Query :=
  Finset.univ.image (fun x : (n : Fin N) × Fin (2^(8*(64*(n.val+1)))) =>
    (⟨x.1.val,BitVec.ofFin x.2⟩ : Query))
theorem mem_bound {N : ℕ} (q : Query) (ok : q.1 < N) : q ∈ tableBound N := by
  unfold tableBound
  rw [Finset.mem_image]
  exact ⟨⟨⟨q.1,ok⟩,q.2.toFin⟩,Finset.mem_univ _,rfl⟩

def Covers (D : Finset Query) : Prop := ∀ s : MachineState, hashInput s ∈ D

theorem enlarge (D : Finset Query) : ∃ E : Finset Query, D ⊆ E ∧ Covers E := by
  refine ⟨D ∪ tableBound (2^64), Finset.subset_union_left, ?_⟩
  intro s
  apply Finset.mem_union_right
  apply mem_bound
  change (s.getReg .x11).toNat / 64 - 1 < 2^64
  have h := (s.getReg .x11).isLt
  omega

variable {D : Finset Query} {α : Type} {h : Hash}

def freeCells (s : MachineState) (D : Finset Query) : Set D :=
  {d | row2752 d.val = none ∧ d.val ∉ Set.range (message s)}

theorem fixed (s : MachineState) (D : Finset Query) : Fixed s (freeCells s D) :=
  ⟨fun _ e => e.1,fun _ e => e.2⟩

theorem filter_within (P : Query → Prop) {A : Set Query} (x : OracleComp HashSpec α)
    (ok : Within A (Asked.projected P h) x) :
    Within {q | q ∈ A ∧ P q} h (Asked.restrict P x) := by
  induction x using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind q k ih =>
    change q ∈ A ∧ Within A (Asked.projected P h) (k (Asked.projected P h q)) at ok
    change Within {q | q ∈ A ∧ P q} h (if P q then (HashSpec.query q : OracleComp HashSpec (BitVec 256)) >>=
      fun a => Asked.restrict P (k a) else Asked.restrict P (k 0))
    by_cases e : P q
    · rw [if_pos e]
      rw [show Asked.projected P h q = h q by simp [Asked.projected, e]] at ok
      exact show (q ∈ A ∧ P q) ∧ Within {q | q ∈ A ∧ P q} h (Asked.restrict P (k (h q)))
        from ⟨⟨ok.1,e⟩,ih (h q) ok.2⟩
    · rw [if_neg e]
      rw [show Asked.projected P h q = 0 by simp [Asked.projected, e]] at ok
      exact ih 0 ok.2

theorem within_row (s : MachineState) (p : Place) (j : ℕ) (hj : j ≤ 3)
    (x : OracleComp HashSpec α) (bound : ∀ g, Within (↑D : Set Query) g x) :
    Within (liftD (C s (freeCells s D) ∪ R D j p)) h
      (Asked.restrict (permitted (addr j p)) x) := by
  refine within_mono ?_ _ (filter_within _ x (bound _))
  rintro q ⟨hq,nm,eq⟩
  refine ⟨hq,?_⟩
  cases e : row2752 q with
  | some b => exact Or.inr ⟨hj,e.trans (congrArg some (eq b e))⟩
  | none =>
    refine Or.inl (Or.inr (Or.inr (Or.inr ⟨e,?_⟩)))
    rintro ⟨r,rfl⟩
    exact nm (BitVec.eq_of_toNat_eq (message_tag s r))

end
end Alias29.U2752.Signer.Scan.TargetStages.Guard
