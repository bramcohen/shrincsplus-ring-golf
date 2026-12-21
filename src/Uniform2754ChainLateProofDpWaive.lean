import Uniform2754ChainLateProofDpAdmission

/-! Any selected rebate is a terminal extra. It is unique in its block. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
variable {n j : ℕ} {k : Fin 3} {x : Ticket} {y : Bucket n} {a : Schedule n j}
open CensusDp

def mayWaive (k : Fin 3) (x : Ticket) (y : Bucket n) (z : Trace n j) (i : Fin n) (t : ℕ) :=
  t ≤ j ∧ rebated j (CensusDp.base j) t (flagsAt k x y z t) ∧
    seen z i (t+1) ∧ 1 < rawFactor k x (y i) j (t+1)

variable {z : Trace n j} {i q : Fin n} {t u : ℕ}

theorem waive_last {p : Profile} {s : Finset (Fin n)} (ok : realizes k x y p z s)
    (h : mayWaive k x y z i t) : finish z i = t+1 := by
  obtain ⟨a,plan,e⟩ := ok.2.2
  obtain ⟨hi,re,hit,extra⟩ := h
  rw [←e,seen_encode _ _ _ _ _ _ (by omega)] at hit
  have late := (rebate_bit _ _ _ _).mp re
  exact extraStops plan hit (by omega) (by omega) extra

theorem waive_order (long : 12 ≤ j) (h : mayWaive k x y z i t)
    (g : mayWaive k x y z q u) (same : t/4 = u/4) : u ≤ t := by
  by_contra! lt
  obtain ⟨hi,re,hit,extra⟩ := h
  have late := ((rebate_bit _ _ _ _).mp re).1
  have off := ((rebate_bit _ _ _ _).mp g.2.1).2
  have bit : (flagsAt k x y z u).testBit (blockBit (CensusDp.base j) u) = true := by
    rw [flagsAt,record_bit]
    refine ⟨t,lt,?_,.inl ?_,?_⟩
    · unfold startDate CensusDp.base
      split <;> omega
    · unfold dayExtra
      exact decide_eq_true ⟨i,hit,extra⟩
    · unfold blockBit CensusDp.base
      omega
  exact Bool.false_ne_true (off.symm.trans bit)

def waived (w : Fin n → ℕ → Prop) : Finset (Fin n) :=
  univ.filter (fun i => ∃ t, w i t)

theorem waive_valid (long : 12 ≤ j) {p : Profile} {s : Finset (Fin n)}
    (ok : realizes k x y p z s) {w : Fin n → ℕ → Prop}
    (pay : ∀ i t, w i t → mayWaive k x y z i t)
    (one : ∀ i q t, w i t → w q t → i = q) :
    (∀ i ∈ waived w, 1 < rawFactor k x (y i) j (finish z i)) ∧
    Set.InjOn (fun i => (finish z i-1)/4) (↑(waived w)) := by
  constructor
  · intro i hi
    obtain ⟨t,h⟩ := (mem_filter.mp hi).2
    rw [waive_last ok (pay i t h)]
    exact (pay i t h).2.2.2
  · intro i hi q hq same
    obtain ⟨t,h⟩ := (mem_filter.mp hi).2
    obtain ⟨u,g⟩ := (mem_filter.mp hq).2
    change (finish z i-1)/4 = (finish z q-1)/4 at same
    have ti := pay i t h
    have uq := pay q u g
    rw [waive_last ok ti,waive_last ok uq,Nat.add_sub_cancel,Nat.add_sub_cancel] at same
    have e := le_antisymm (waive_order long ti uq same) (waive_order long uq ti same.symm)
    subst u
    exact one i q t h g

def datedFee (k : Fin 3) (x : Ticket) (y : Bucket n) (z : Trace n j)
    (w : Fin n → ℕ → Prop) (t : ℕ) (i : Fin n) : ℚ :=
  if seen z i (t+1) ∧ ¬w i t then rawFactor k x (y i) j (t+1) else 1

theorem waive_at (long : 12 ≤ j) {p : Profile} {s : Finset (Fin n)}
    (ok : realizes k x y p z s) {w : Fin n → ℕ → Prop}
    (pay : ∀ i t, w i t → mayWaive k x y z i t)
    (one : ∀ i q t, w i t → w q t → i = q)
    (F : ℕ → Fin n → ℚ) (fee : ∀ t i, 1 ≤ F t i)
    (last : ∀ t i, finish z i = t+1 → seen z i (t+1) → ¬w i t →
      F t i = rawFactor k x (y i) j (t+1)) :
    affordable k x y j (finish z)
      (∏ t ∈ range (j+1), ∏ i, F t i) := by
  obtain ⟨extra,inj⟩ := waive_valid long ok pay one
  refine ⟨waived w,extra,inj,?_⟩
  let f := fun i => rawFactor k x (y i) j (finish z i)
  have pos (i) : 0 < f i := by unfold f rawFactor; split_ifs <;> norm_num
  change (∏ i, f i) / (∏ i ∈ waived w, f i) ≤ _
  rw [←prod_sdiff (subset_univ (waived w)),mul_div_cancel_right₀ _
    (prod_pos (fun i _ => pos i)).ne',prod_comm]
  refine le_trans (prod_le_prod (fun i _ => (pos i).le) ?_)
    (prod_le_prod_of_subset_of_one_le (sdiff_subset (s:=univ) (t:=waived w))
      (fun i _ => zero_le_one.trans (one_le_prod fun t _ => fee t i))
      (fun i _ _ => one_le_prod fun t _ => fee t i))
  intro i hi
  obtain ⟨a,plan,e⟩ := ok.2.2
  have hit := (lastReached (plan.2.2 i)).1
  have top := (plan.2.2 i).2.1
  cases he : finish z i with
  | zero =>
    unfold f
    rw [he,rawFactor,if_pos (.inl rfl)]
    exact one_le_prod fun t _ => fee t i
  | succ t =>
    have yes : seen z i (t+1) := by
      rw [←e,seen_encode _ _ _ _ _ _ (by omega)]
      rwa [he] at hit
    have no : ¬w i t := fun h => (mem_sdiff.mp hi).2
      (mem_filter.mpr ⟨mem_univ _,t,h⟩)
    have sub : {t} ⊆ range (j+1) := singleton_subset_iff.mpr (mem_range.mpr (by omega))
    have h := prod_le_prod_of_subset_of_one_le (f:=fun u => F u i)
      sub (fun u _ => zero_le_one.trans (fee u i)) (fun u _ _ => fee u i)
    rw [prod_singleton,last t i he yes no] at h
    unfold f
    rwa [he]

theorem waive_charge (long : 12 ≤ j) {p : Profile} {s : Finset (Fin n)}
    (ok : realizes k x y p z s) {w : Fin n → ℕ → Prop}
    (pay : ∀ i t, w i t → mayWaive k x y z i t)
    (one : ∀ i q t, w i t → w q t → i = q) :
    affordable k x y j (finish z)
      (∏ t ∈ range (j+1), ∏ i, datedFee k x y z w t i) := by
  refine waive_at long ok pay one _ ?_ ?_
  · intro t i
    unfold datedFee rawFactor
    split_ifs <;> norm_num
  · exact fun _ _ _ yes no => if_pos ⟨yes,no⟩

#print axioms waive_valid
#print axioms waive_charge
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
