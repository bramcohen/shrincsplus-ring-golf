import Uniform2754ChainLateProofCensus

/-! The last date reached by a lane can be reconstructed after forgetting
all uses on already retained lanes. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
namespace StopCover

variable {n j : ℕ} {k : Fin 3} {x v : Ticket} {a : Schedule n j} {i : Fin n}

def reached (k : Fin 3) (x v : Ticket) (a : Schedule n j) (i : Fin n) : ℕ → Prop
  | 0 => True
  | t+1 => (reached k x v a i t ∧ together k x v t) ∨ Logged a i (t+1)

theorem lastReached {r : ℕ} (hr : stopped k x a i v r) :
    reached k x v a i r ∧ ∀ t ≤ j+1, reached k x v a i t → t ≤ r := by
  obtain ⟨lo,_,prev,last⟩ := hr
  obtain ⟨hit,top,_⟩ := anchorSpec a i
  have start : reached k x v a i (anchor a i) := by
    rcases hit with e|g
    · rw [e,reached]
      trivial
    · cases e : anchor a i with
      | zero => exact True.intro
      | succ u => rw [reached]; exact .inr (e ▸ g)
  constructor
  · suffices ∀ t, anchor a i ≤ t → t ≤ r → reached k x v a i t from this r lo le_rfl
    intro t
    induction t with
    | zero => exact fun _ _ => True.intro
    | succ t ih =>
      intro h u
      by_cases eq : anchor a i = t+1
      · exact eq ▸ start
      rw [reached]
      exact .inl ⟨ih (by omega) (by omega),prev t (by omega) u⟩
  · intro t
    induction t with
    | zero => exact fun _ _ => Nat.zero_le _
    | succ t ih =>
      intro ht h
      rw [reached] at h
      rcases h with ⟨h,c⟩|g
      · have le := ih (by omega) h
        by_cases e : t = r
        · exact (last (by omega) (e ▸ c)).elim
        omega
      · exact (top _ g).trans lo

def lastDate (j : ℕ) (seen : ℕ → Prop) := ((range (j+2)).filter seen).sup id

theorem lastDate_eq {r : ℕ} (hr : stopped k x a i v r) :
    lastDate j (reached k x v a i) = r := by
  obtain ⟨hit,up⟩ := lastReached hr
  apply le_antisymm
  · apply Finset.sup_le
    intro t ht
    obtain ⟨mem,ok⟩ := mem_filter.mp ht
    exact up t (Nat.le_of_lt_succ (mem_range.mp mem)) ok
  · exact le_sup (f:=id) (mem_filter.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le hr.2.1),hit⟩)

#print axioms lastDate_eq
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
