import Uniform2754LatePrefixPairJoin

/-! Interpret all pending modes at a natural date, including date zero
and dates without a pair. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix
variable {y : Fin n → Ticket} {tr : Trace n j}

def paired (tr : Trace n j) (t : ℕ) : Bool :=
  match atTime tr t with
  | some (.inr _) => true
  | _ => false

def queued (tr : Trace n j) : ℕ → Bool
  | 0 => false
  | t+1 => paired tr t

def modeOf (x : Ticket) (y : Fin n → Ticket) (tr : Trace n j) : ℕ → ℕ
  | 0 => 0
  | t+1 =>
    match atTime tr t with
    | some (.inr p) => pendingMode x y p t
    | _ => 0

theorem mode_spec (h : Legal k x y tr) (t : ℕ) :
    (waiting tr t).card = 2*(queued tr t).toNat ∧
    (free x tr t ↔ queued tr t = true ∧ modeOf x y tr t = 0) ∧
    (joins k x y t (waiting tr t)).card = (decide (modeOf x y tr t = 2)).toNat ∧
    modeOf x y tr t < (if queued tr t then 3 else 1) := by
  have empty {u : ℕ} (none : waiting tr u = ∅) : ¬free x tr u := by
    rintro ⟨⟨i,hit⟩,_⟩
    have mem : i ∈ waiting tr u := mem_filter.mpr ⟨mem_univ _,hit⟩
    simp [none] at mem
  cases t with
  | zero =>
    simp [waiting_zero,empty (waiting_zero tr),joins,queued,modeOf]
  | succ t =>
    cases e : atTime tr t with
    | none =>
      have w : waiting tr (t+1) = ∅ := by ext i; simp [waiting_iff,e]
      simp [w,empty w,joins,queued,modeOf,paired,e]
    | some a =>
      cases a with
      | inl q =>
        have w : waiting tr (t+1) = ∅ := by ext i; simp [waiting_iff,e]
        simp [w,empty w,joins,queued,modeOf,paired,e]
      | inr p =>
        have w := (uses_pair e).2
        have lt : t < j := by by_contra no; simp [atTime,no] at e
        let u : Fin j := ⟨t,lt⟩
        have hit : tr u = some (.inr p) := by simpa [atTime,lt,u] using e
        have inj := pair_injective h u p hit
        have service : free x tr (t+1) ↔ pendingMode x y p t = 0 := (pending_info h hit).2.2
        have join := pending_joins h hit
        have bound : pendingMode x y p t < 3 := by
          unfold pendingMode pairMode
          dsimp only
          split <;> decide
        simp only [queued,modeOf,paired,e,Bool.toNat_true,if_true,true_and]
        refine ⟨?_,service,?_,bound⟩
        · rw [w,card_image_of_injective _ inj,card_univ]
          decide
        · change (joins k x y (u.val+1) _).card = (decide (pendingMode x y p u.val = 2)).toNat
          rw [join]
          split <;> rename_i e <;> simp [e]

theorem busy_size (h : Legal k x y tr) (t : ℕ) :
    (busy k x y tr t).card = (active k x y tr t).card + 2*(queued tr t).toNat := by
  rw [busy,card_union_of_disjoint (busy_disjoint h t),(mode_spec h t).1]

#print axioms mode_spec
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
