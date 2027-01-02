import Uniform2752RetainedPrefixMatching
import Uniform2752LargeSweepHistory

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Prefix
open Finset Donor
open scoped Classical
noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 950000
set_option maxRecDepth 10000

section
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
end

section
variable {I L X : Type} [Fintype L] [DecidableEq L] [DecidableEq X] {n : ℕ}
    (a : Fin n → Request I L X) (D : Finset I)

def seen : ℕ → I → Ledger I L X
  | 0, _ => (Donor.History.blank,D)
  | t+1, i =>
    if ht : t < n then
      let v := a ⟨t,ht⟩
      v.record.next (seen t i) (v.pick i)
    else seen t i

theorem seen_step (t : Fin n) (i : I) :
    seen a D (t.val+1) i = (a t).record.next (seen a D t.val i) ((a t).pick i) := by
  rw [seen,dif_pos t.isLt]

theorem seen_mem (t : ℕ) (i j : I) :
    j ∈ (seen a D t i).2 ↔ j ∈ D ∧ ∀ r : Fin n, r.val < t → (a r).pick j = (a r).pick i := by
  induction t with
  | zero => simp [seen]
  | succ t ih =>
    rw [seen]
    split
    next h =>
      simp only [Request.record,mem_filter,ih]
      refine ⟨fun e => ⟨e.1.1,fun r hr => ?_⟩,fun e =>
        ⟨⟨e.1,fun r hr => e.2 r (by omega)⟩,e.2 ⟨t,h⟩ (by simp)⟩⟩
      by_cases lt : r.val < t
      · exact e.1.2 r lt
      rw [show r = ⟨t,h⟩ from Fin.ext (by simp; omega)]
      exact e.2
    next h =>
      rw [ih]
      exact and_congr_right fun _ => forall_congr' fun r =>
        imp_congr_left (by omega)

theorem seen_self (t : ℕ) (i : I) (hi : i ∈ D) : i ∈ (seen a D t i).2 :=
  (seen_mem a D t i i).mpr ⟨hi,fun _ _ => rfl⟩

theorem seen_source (t : ℕ) (i : I) (l : L) (x : X)
    (src : (seen a D t i).1.val l = some x) :
    ∃ r : Fin n, r.val < t ∧ (a r).key = x ∧ (a r).pick i = l ∧
      ∀ z : Fin n, r < z → z.val < t → (a z).pick i ≠ l := by
  induction t with
  | zero => simp [seen,Donor.History.blank] at src
  | succ t ih =>
    rw [seen] at src
    by_cases h : t < n
    · let z : Fin n := ⟨t,h⟩
      rw [dif_pos h] at src
      change ((seen a D t i).1.update ((a z).pick i) (a z).key).val l = some x at src
      by_cases eq : (a z).pick i = l
      · rw [eq] at src
        have same : (a z).key = x := by simpa [Donor.History.update] using src
        exact ⟨z,by simp [z],same,eq,fun y hy ht => by simp [z,Fin.lt_def] at hy; omega⟩
      simp only [Donor.History.update,if_neg (Ne.symm eq)] at src
      split at src
      · contradiction
      obtain ⟨r,hr,hk,hl,late⟩ := ih src
      refine ⟨r,by omega,hk,hl,fun y hy ht => ?_⟩
      by_cases e : y = z
      · exact e.symm ▸ eq
      exact late y hy (by have hne : y.val ≠ t := fun h => e (Fin.ext h); omega)
    rw [dif_neg h] at src
    obtain ⟨r,hr,hk,hl,late⟩ := ih src
    exact ⟨r,by omega,hk,hl,fun y hy _ => late y hy (by omega)⟩
end

variable {I L X : Type} [Fintype L] [DecidableEq L] [DecidableEq X] {n : ℕ}
    (a : Fin n → Request I L X) (D : Finset I)
    (date site : X → ℕ) (b : L → Last)

def release (s : Ledger I L X) (l : L) : Last :=
  (s.1.val l).elim (b l) fun x => .released (date x) (site x)

theorem release_start (i : I) :
    release date site b (seen a D 0 i) = b := by
  funext l
  rfl

theorem release_step (stamp : X → ℕ) (time : ∀ t, stamp (a t).key = t.val)
    (t : Fin n) (i : I) :
    release date site b (seen a D (t.val+1) i) =
      Function.update (release date site b (seen a D t.val i)) ((a t).pick i)
        (.released (date (a t).key) (site (a t).key)) := by
  rw [seen_step]
  funext l
  by_cases h : l = (a t).pick i
  · subst l
    rw [Function.update_self]
    simp only [release,Request.record,Donor.History.update,if_true,Option.elim]
  have ne : (seen a D t.val i).1.val l ≠ some (a t).key := by
    intro src
    obtain ⟨r,hr,hk,_⟩ := seen_source a D t.val i l _ src
    have e := congrArg stamp hk
    rw [time,time] at e
    omega
  rw [Function.update_of_ne h]
  simp only [release,Request.record,Donor.History.update,if_neg h,if_neg ne]

theorem seen_unused (t : ℕ) (i : I) (l : L)
    (empty : (seen a D t i).1.val l = none)
    (stamp : X → ℕ) (time : ∀ r, stamp (a r).key = r.val) :
    ∀ r : Fin n, r.val < t → (a r).pick i ≠ l := by
  induction t with
  | zero => intro r hr; omega
  | succ t ih =>
    by_cases h : t < n
    · let z : Fin n := ⟨t,h⟩
      have ne : (seen a D t i).1.val l ≠ some (a z).key := by
        intro src
        obtain ⟨r,hr,hk,_⟩ := seen_source a D t i l _ src
        have e := congrArg stamp hk
        rw [time,time] at e
        exact (ne_of_lt hr) e
      rw [seen,dif_pos h] at empty
      change ((seen a D t i).1.update ((a z).pick i) (a z).key).val l = none at empty
      simp only [Donor.History.update,if_neg ne] at empty
      split at empty
      · contradiction
      next hl =>
        intro r hr
        by_cases e : r = z
        · subst r
          exact Ne.symm hl
        exact ih empty r (by have hne : r.val ≠ t := fun h => e (Fin.ext h); omega)
    rw [seen,dif_neg h] at empty
    exact fun r _ => ih empty r (by omega)

end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Prefix
