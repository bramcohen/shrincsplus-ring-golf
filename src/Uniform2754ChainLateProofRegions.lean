import Uniform2754ChainLateProofFreeze
import Uniform2754ChainLateProofSnapshot
import Uniform2754ChainLateProofSelect
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
noncomputable section
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

variable {b : Bucket n} {a : Schedule n j} {owner : Fin n}
def recorded (hj : j < 44) (s : ∀ i, Exit k x b a owner i) : Population k n j x where
  H i := (s i).H
  R := univ.filter fun i => (s i).status = 2
  C := univ.filter fun i => (s i).status = 1
  U := univ.filter fun i => (s i).status = 0
  disjoint := by
    apply disjoint_left.mpr
    intro i hi hu
    simp only [mem_filter] at hi hu
    omega
  separate := by
    apply disjoint_left.mpr
    intro i hi hu
    simp only [mem_union,mem_filter] at hi hu
    rcases hu with h|h <;> omega
  all := by
    intro i
    simp only [mem_union,mem_filter,mem_univ,true_and]
    cases s i <;> simp [Exit.status]
  r i := (s i).stopAt
  d i := (s i).offset
  inner := owner
  valid := by
    intro i hi
    have m := (mem_filter.mp hi).2
    cases e : s i with
    | gone r d ok last => exact ⟨ok.1,ok.2.1,ok.2.2.1,ok.2.2.2.1⟩
    | _ => simp [e,Exit.status] at m
  site := by
    intro i hi y hy
    replace hi := (mem_filter.mp hi).2
    cases e : s i with
    | gone r d ok last =>
      rw [e] at hy
      have g : frozen k r (b i) y := hy
      simp only [Exit.stopAt,Exit.offset,g.1 r le_rfl]
      exact ok.2.2.2.2.2.1
    | _ => simp [e,Exit.status] at hi
  unique := by
    intro i hi
    replace hi := (mem_filter.mp hi).2
    cases e : s i with
    | gone r d ok last => exact ok.2.2.2.2.2.2
    | _ => simp [e,Exit.status] at hi
  stable := by
    intro i hi
    replace hi := (mem_filter.mp hi).2
    cases e : s i with
    | gone r d ok last =>
      have le := ok.2.1
      exact frozenExposed k r (b i) (by omega)
    | _ => simp [e,Exit.status] at hi
  untouched := by
    intro i hi
    replace hi := (mem_filter.mp hi).2
    cases e : s i with
    | unused off clear => rfl
    | _ => simp [e,Exit.status] at hi
  center := by
    intro i hi y hy
    replace hi := (mem_filter.mp hi).2
    cases e : s i with
    | follow same =>
      rw [e] at hy
      have g : frozen k (j+1) (b i) y := hy
      exact (g.1 _ le_rfl).trans same
    | _ => simp [e,Exit.status] at hi
  stay := by
    intro i hi
    replace hi := (mem_filter.mp hi).2
    cases e : s i with
    | follow same => exact frozenExposed k (j+1) (b i) (by omega)
    | _ => simp [e,Exit.status] at hi
end
noncomputable section
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

variable {b : Bucket n} {a : Schedule n j} {owner : Fin n}

def served (k : Fin 3) (x : Ticket) (b : Bucket n) (t : ℕ) :=
  Direct (Event.tapes k b) (Event.path k x) (Event.digits ∘ b) (Event.digits x) t ∨
    Immediate (Event.tapes k b) (Event.path k x) t

theorem replayAll (hj : j < 44) (s : ∀ i, Exit k x b a owner i)
    (ok : ∀ t, selected k x b t.val (a t)) {y : Bucket n}
    (e : history (recorded hj s).H y) (t : Fin j) : served k x y t.val := by
  have data (i : Fin n) (r : ℕ) (g : Logged a i r) := (s i).hasLog g (y:=y i) (e i)
  have obs := ok t
  cases h : a t with
  | inl q =>
    obtain ⟨i,u⟩ := q
    rw [h,selected] at obs
    have fr := data i _ (.single t u h)
    left
    cases u
    · right
      refine ⟨i,?_,?_⟩
      · change Alias29.step ((Event.path k (y i)).site t.val) (!((Event.path k (y i)).dir t.val)) = _
        rw [fr.1 t.val (by omega),fr.2.1 t.val (by omega)]
        exact obs.1
      · change Event.digits x t.val ≤ Event.digits (y i) t.val
        rw [fr.2.2]
        exact obs.2 rfl
    · left
      exact ⟨i,(fr.1 _ le_rfl).trans obs.1⟩
  | inr p =>
    rw [h,selected] at obs
    right
    intro z
    have fr := data (p z) _ (.double t p z h rfl)
    refine ⟨p z,?_⟩
    change Pair ((Event.path k (y (p z))).site (t.val+1)) _
    rw [fr.1 _ (by omega)]
    exact obs.2 z
end
noncomputable section
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

variable {a : Schedule n j} {b : Bucket n}

def anchor (a : Schedule n j) (i : Fin n) :=
  ((range (j+2)).filter (Logged a i)).sup id

theorem anchorSpec (a : Schedule n j) (i : Fin n) :
    (anchor a i = 0 ∨ Logged a i (anchor a i)) ∧
    (∀ t, Logged a i t → t ≤ anchor a i) ∧ anchor a i ≤ j+1 := by
  let T := (range (j+2)).filter (Logged a i)
  have mem (t : ℕ) (h : Logged a i t) : t ∈ T := mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le h.valid.2),h⟩
  have up (t : ℕ) (h : Logged a i t) : t ≤ anchor a i := le_sup (f:=id) (mem t h)
  have last : anchor a i ≤ j+1 := by
    change T.sup id ≤ j+1
    apply Finset.sup_le
    intro t ht
    exact (show Logged a i t from (mem_filter.mp ht).2).valid.2
  refine ⟨?_,up,last⟩
  by_cases ne : T.Nonempty
  · have h := (mem_filter.mp (T.max'_mem ne)).2
    have eq : anchor a i = T.max' ne :=
      le_antisymm (Finset.sup_le fun t ht => le_max' T t ht) (up _ h)
    exact .inr (eq.symm ▸ h)
  have e : T = ∅ := not_nonempty_iff_eq_empty.mp ne
  left
  change T.sup id = 0
  rw [e,sup_empty]
  rfl

def stopped (k : Fin 3) (x : Ticket) (a : Schedule n j) (i : Fin n) (y : Ticket) (r : ℕ) :=
  anchor a i ≤ r ∧ r ≤ j+1 ∧
  (∀ t, anchor a i ≤ t → t < r → together k x y t) ∧
  (r < j+1 → ¬together k x y r)

theorem canonical (h : prior k j x b) (ok : ∀ t, selected k x b t.val (a t))
    (fallback i : Fin n) :
    ∃ z : Exit k x b a (selectedInner a (Event.path k x) fallback) i,
      stopped k x a i (b i) z.stopAt := by
  obtain ⟨event,top,up⟩ := anchorSpec a i
  by_cases c : together k x (b i) (anchor a i)
  · by_cases bad : ∃ u, anchor a i ≤ u ∧ u ≤ j+1 ∧ ¬together k x (b i) u
    · set r := Nat.find bad with er
      have spec := Nat.find_spec bad
      rw [← er] at spec
      obtain ⟨lo,hi,diff⟩ := spec
      have lt : anchor a i < r := lt_of_le_of_ne lo (by
        intro e
        exact diff (e ▸ c))
      have pre (t : ℕ) (l : anchor a i ≤ t) (u : t < r) : together k x (b i) t := by
        by_contra w
        exact (Nat.find_min bad u) ⟨l,by omega,w⟩
      have eq : r-1+1=r := by omega
      have prev := pre (r-1) (by omega) (by omega)
      have nz : ¬together k x (b i) (r-1+1) := by rw [eq];exact diff
      have before : r < j+1 := by
        by_contra z
        have e : r-1=j := by omega
        rw [e] at prev nz
        exact nz (noLast h prev)
      obtain ⟨bit,site⟩ := nearDeparture k x (b i) j (r-1) prev nz
      rw [eq] at site
      have g : releasedAt k x j b (selectedInner a (Event.path k x) fallback) i r (if bit then 1 else -1) :=
        ⟨by omega,hi,by split <;> decide,by split <;> decide,diff,site,by omega⟩
      exact ⟨.gone r _ g (fun t w => (top t w).trans lo),lo,hi,pre,fun _ => diff⟩
    · have pre (t : ℕ) (l : anchor a i ≤ t) (u : t ≤ j+1) : together k x (b i) t :=
        Classical.byContradiction fun z => bad ⟨t,l,u,z⟩
      exact ⟨.follow (pre _ up le_rfl),up,le_rfl,fun t l u => pre t l u.le,fun e => (lt_irrefl _ e).elim⟩
  rcases event with eq | hit
  · rw [eq] at c
    have off : Event.owner k (b i) ≠ Event.owner k x := by
      intro e
      apply c
      apply Fin.ext
      change (Event.owner k (b i)).val = (Event.owner k x).val
      rw [e]
    have clear (t : ℕ) (ht : Logged a i t) : False := by
      have := ht.valid.1
      have := top t ht
      omega
    exact ⟨.unused off clear,eq.le,Nat.zero_le _,fun t _ lt => (Nat.not_lt_zero _ lt).elim,fun _ => c⟩
  obtain ⟨d,lo,hi,site,unique⟩ := Logged.release ok fallback hit
  exact ⟨.gone _ d ⟨hit.valid.1,up,lo,hi,c,site,unique⟩ top,
    le_rfl,up,fun _ l u => (l.not_gt u).elim,fun _ => c⟩
theorem stopUnique {a : Schedule n j} {i : Fin n} {y : Ticket} {r t : ℕ}
    (hr : stopped k x a i y r) (ht : stopped k x a i y t) : r = t := by
  obtain ⟨lr,ur,pre,finish⟩ := hr
  obtain ⟨lt,ut,pre',finish'⟩ := ht
  rcases lt_trichotomy r t with h|h|h
  · exact (finish (h.trans_le ut) (pre' r lr h)).elim
  · exact h
  · exact (finish' (h.trans_le ur) (pre t lt h)).elim

theorem stopped.copy {a : Schedule n j} {i : Fin n} {r : ℕ} {u y : Ticket}
    (s : stopped k x a i u r) (pre : frozen k r u y) : stopped k x a i y r := by
  refine ⟨s.1,s.2.1,fun t ht h => ?_,fun h e => ?_⟩
  · exact (pre.1 t h.le).trans (s.2.2.1 t ht h)
  · exact s.2.2.2 h ((pre.1 r le_rfl).symm.trans e)

theorem replayStop {a : Schedule n j} {b : Bucket n} {i own : Fin n} {y : Ticket}
    (z : Exit k x b a own i) (s : stopped k x a i (b i) z.stopAt) (h : z.H y) :
    stopped k x a i y z.stopAt := by
  cases z with
  | follow same => exact s.copy h
  | gone r d ok latest => exact s.copy h
  | unused off clear =>
    refine ⟨s.1,s.2.1,fun t _ ht => (Nat.not_lt_zero _ ht).elim,fun _ e => ?_⟩
    apply h
    apply Fin.ext
    exact congrArg (fun a : Site => a.val) e
end
noncomputable section
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


def generated (v : Population k n j x) (b : Bucket n) :=
  ∃ (h : prior k j x b) (a : Schedule n j) (f : Fin n)
    (s : ∀ i, Exit k x b a (selectedInner a (Event.path k x) f) i),
    (∀ t, selected k x b t.val (a t)) ∧ (∀ i, stopped k x a i (b i) (s i).stopAt) ∧ v = recorded h.1 s

def sound (v : Population k n j x) :=
  ∀ y, history v.H y → ∀ t < j, served k x y t

theorem realize (hn : 0 < n) {b : Bucket n} (h : prior k j x b) :
    ∃ v : Population k n j x, history v.H b ∧ sound v ∧ generated v b := by
  obtain ⟨a,ok⟩ := selectSchedule h
  choose s stop using canonical h ok ⟨0,hn⟩
  exact ⟨recorded h.1 s,fun i => (s i).self,(fun y e t ht => replayAll h.1 s ok e ⟨t,ht⟩),h,a,⟨0,hn⟩,s,ok,stop,rfl⟩

def physicalPop (k : Fin 3) (x : Ticket) (hn : 0 < n) (hj : j<44) (b : Bucket n) :
    Population k n j x :=
  if h : prior k j x b then (realize hn h).choose else coarse k x j hn hj fun _ => none

abbrev Region (n : ℕ) := Bucket n → Prop

variable (k : Fin 3) (hn : 0 < n) (hj : j < 44)
def regions (x : Ticket) : Finset (Region n) :=
  (univ.filter (prior k j x)).image (fun b : Bucket n => history (physicalPop k x hn hj b).H)

theorem regionSpec (x : Ticket) {H : Region n} (m : H ∈ regions k hn hj x) :
    ∃ v : Population k n j x, history v.H = H ∧ sound v ∧ ∃ b, H b ∧ generated v b := by
  obtain ⟨b,hb,rfl⟩ := mem_image.mp m
  have h : prior k j x b := (mem_filter.mp hb).2
  rw [physicalPop,dif_pos h]
  obtain ⟨hit,ok,gen⟩ := (realize hn h).choose_spec
  exact ⟨_,rfl,ok,b,hit,gen⟩

def representative (x : Ticket) (H : Region n) : Population k n j x :=
  if m : H ∈ regions k hn hj x then (regionSpec k hn hj x m).choose
  else coarse k x j hn hj (fun _ => none)

theorem represents (x : Ticket) {H : Region n} (m : H ∈ regions k hn hj x) :
    history (representative k hn hj x H).H = H ∧ sound (representative k hn hj x H) := by
  rw [representative,dif_pos m]
  exact ⟨(regionSpec k hn hj x m).choose_spec.1,(regionSpec k hn hj x m).choose_spec.2.1⟩

theorem builtFrom (x : Ticket) {H : Region n} (m : H ∈ regions k hn hj x) :
    ∃ b, H b ∧ generated (representative k hn hj x H) b := by
  rw [representative,dif_pos m]
  exact (regionSpec k hn hj x m).choose_spec.2.2

theorem regionCover (x : Ticket) (b : Bucket n) (h : prior k j x b) :
    ∃ H ∈ regions k hn hj x, history (representative k hn hj x H).H b := by
  let H := history (physicalPop k x hn hj b).H
  have m : H ∈ regions k hn hj x := mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ b,h⟩)
  refine ⟨H,m,?_⟩
  rw [(represents k hn hj x m).1]
  unfold H physicalPop
  rw [dif_pos h]
  exact (realize hn h).choose_spec.1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
