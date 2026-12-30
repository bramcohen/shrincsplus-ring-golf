import Uniform2752RetainedPrefixMatching
import Uniform2752LargeSweepHistory

/-! Keep the complete class of records agreeing on the revealed
labels alongside the last prescription per label. A later overwrite
loses a source, but does not forget an exclusion from the prefix. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Prefix
open Finset Donor
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 10000

abbrev Ledger (I L X : Type) := Donor.History L X × Finset I

structure Request (I L X : Type) where
  key : X
  pick : I → L
  base : ℚ
  extra : X → ℚ
  localFee : Ledger I L X → L → ℚ
  pos : 0 ≤ base
  he : ∀ x, 0 ≤ extra x
  hb : ∀ s l, 0 ≤ localFee s l

variable {I L X : Type} [Fintype L] [DecidableEq L] [DecidableEq X]
    (v : Request I L X)

def Request.basic (s : Ledger I L X) (l : L) :=
  if ∑ j, v.localFee s j ≤ v.base then v.localFee s l else 0

def Request.record : Records (Ledger I L X) L X where
  prev s := s.1.val
  unique s := s.1.property
  next s l := (s.1.update l v.key,s.2.filter fun i => v.pick i = l)
  basic := v.basic
  base := v.base
  extra := v.extra
  cost s l := v.basic s l + (s.1.val l).elim 0 v.extra
  hc s l := by
    apply add_nonneg
    · unfold Request.basic
      split
      · exact v.hb s l
      exact le_rfl
    cases s.1.val l with
    | none => exact le_rfl
    | some x => exact v.he x
  hb s l := by
    unfold Request.basic
    split
    · exact v.hb s l
    exact le_rfl
  he := v.he
  pos := v.pos
  total s := by
    by_cases h : ∑ l, v.localFee s l ≤ v.base
    · simpa only [Request.basic,if_pos h] using h
    simp only [Request.basic,if_neg h,sum_const_zero]
    exact v.pos

theorem Request.charge (s : Ledger I L X) (l : L)
    (h : ∑ j, v.localFee s j ≤ v.base) :
    v.record.cost s l = v.localFee s l + (s.1.val l).elim 0 v.extra := by
  simp only [Request.record,Request.basic,if_pos h]

variable {n : ℕ}

theorem request_order (a : Fin n → Request I L X) (stamp : X → ℕ)
    (s : Ledger I L X) (t : ℕ) (hs : s.1.before stamp t)
    (time : ∀ i, stamp (a i).key = t + i.val) :
    Donor.chronological stamp (List.ofFn fun i => (a i).record) s t := by
  induction n generalizing s t with
  | zero => simp [Donor.chronological]
  | succ n ih =>
    rw [List.ofFn_succ,Donor.chronological]
    have hx : stamp (a 0).key = t := by simpa using time 0
    refine ⟨hs,fun l => ⟨ih (fun i => a i.succ) _ _ (s.1.advance stamp t l _ hs hx) ?_,?_⟩⟩
    · intro i
      rw [time,Fin.val_succ]
      omega
    · intro w hw j x h old
      have mem : w ∈ List.ofFn (fun i : Fin n => (a i.succ).record) :=
        List.mem_of_mem_head? hw
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
      exact s.1.old l j (a 0).key x h (by intro eq; rw [← eq,hx] at old; omega)

theorem request_priced (a : Fin n → Request I L X) (s : Ledger I L X) :
    Donor.priced (List.ofFn fun i => (a i).record) s := by
  induction n generalizing s with
  | zero => simp [Donor.priced]
  | succ n ih =>
    rw [List.ofFn_succ,Donor.priced]
    exact fun _ => ⟨le_rfl,ih (fun i => a i.succ) _⟩

theorem request_reachable [Fintype X] (a : Fin n → Request I L X)
    (stamp : X → ℕ) (D : Finset I) (time : ∀ i, stamp (a i).key = i.val) :
    Donor.reachable (List.ofFn fun i => (a i).record) (Donor.History.blank,D) univ := by
  apply reachable_of_overwrite _ _ _ (inside_all _ _) _ (request_priced a _)
  exact overwritten_of_order _ _ _ 0 (request_order a stamp _ 0
    (by simp [Donor.History.before,Donor.History.blank]) (by simpa using time))

#print axioms request_reachable
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Prefix
