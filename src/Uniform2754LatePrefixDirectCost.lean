import Uniform2754LatePrefixPendingCost

/-! Extract the raw pin probability from each plan and pay for
new releases from the two types of transition fees. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix
variable {y : Fin n → Ticket} {tr : Trace n j} {t : ℕ} {s : State}
variable {μ : Fin n → ℕ} {p : ℚ} {i : Fin n}

def Plan.raw (r : Row) (t : ℕ) (d : Fin n → ℕ) : Plan n → ℚ
  | .idle => 1
  | .direct _ i _ far =>
    (if far then unitRate (lanePoint r d t 1024 i) else unitRate (lanePoint r d t 2049 i)) / 2
  | .pair _ _ i u =>
    unitRate (lanePoint r d (t+1) 1024 i) * unitRate (lanePoint r d (t+1) 1023 u)

def Plan.fee (discount : Bool) : Plan n → ℕ
  | .direct _ _ v f => if !v && f && !discount then 2 else 1
  | _ => 1

theorem Plan.mass_eq (r : Row) (t : ℕ) (s : State) (d : Fin n → ℕ) (p : Plan n) :
    Plan.mass r t s d p = p.raw r t d * p.fee (rebate r t s && !s.pending) := by
  cases p <;> simp [Plan.mass,Plan.raw,Plan.fee,apply_ite (Nat.cast : ℕ → ℚ)]

theorem single_waived (h : Legal k x y tr) (b : Bool) {v : Bool}
    (e : atTime tr t = some (.inl (i,v))) :
    i ∈ waived k x y tr t b ↔ (b && !queued tr t && !v && decide (¬central k x y i t)) = true := by
  rw [←due_queued]
  cases q : due tr t with
  | none =>
    cases b <;> cases v <;> cases f : decide (¬central k x y i t) <;>
      simp [waived,waive,q,selection,e,f,Plan.alternate]
  | some l =>
    have off := h.inactive (t:=t) (mem_union_left _ (singles_iff.mpr ⟨v,e⟩))
    have ne : i ≠ l (!(previous x t)) :=
      fun eq => off (mem_union_right _ (due_wait.mpr ⟨_,_,q,eq.symm⟩))
    cases b <;> simp [waived,waive,q,ne]

theorem single_cost (h : Legal k x y tr) (t : ℕ) (b : Bool) :
    (∏ i ∈ singles tr t, releaseCost k x y t (waived k x y tr t b) i) =
      (selection k x y tr t).fee (b && !queued tr t) := by
  cases e : atTime tr t with
  | none =>
    have nil : singles tr t = ∅ := by ext u; simp [singles_iff,e]
    simp [nil,selection,e,Plan.fee]
  | some a =>
    cases a with
    | inr l =>
      have nil : singles tr t = ∅ := by ext u; simp [singles_iff,e]
      simp [nil,selection,e,Plan.fee]
    | inl q =>
      obtain ⟨u,v⟩ := q
      have one : singles tr t = {u} := by ext i; simp [singles_iff,e,eq_comm]
      rw [one,prod_singleton]
      have lift := (actual_service h e).2.2.1
      simp only [selection,e,Plan.fee,releaseCost,single_waived h b e,lift,
        priorFee,←Int.natAbs_eq_zero,direct_size]
      cases v <;> cases decide (¬central k x y u t) <;> cases (b && !queued tr t) <;> decide

theorem release_product (h : Legal k x y tr) (t : ℕ) (b : Bool) :
    (∏ i ∈ touched k x y tr t, (releaseCost k x y t (waived k x y tr t b) i : ℚ)) =
      ((drawAt x y tr t).charge (queued tr t) b (previous x t) : ℚ) *
        (selection k x y tr t).fee (b && !queued tr t) := by
  have dis : Disjoint (busy k x y tr t) (singles tr t) := by
    exact disjoint_left.mpr fun i hb hs => h.inactive (mem_union_left _ hs) hb
  rw [←Nat.cast_prod,touched,prod_union dis,busy,prod_union (busy_disjoint h t),
    prod_eq_one (fun _ hi => active_unit _ hi),one_mul,pending_cost h,single_cost h,Nat.cast_mul]

#print axioms release_product
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
