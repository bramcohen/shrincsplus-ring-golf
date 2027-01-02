import Uniform2752RetainedPrefixTape
import Uniform2752RetainedLocal
import Uniform2752RetainedPrefixMatching
import Uniform2752RetainedPrefixSeen
import Uniform2752RetainedPrefixPositive
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Prefix
noncomputable section
open Finset Contacts Donor Contacts.Labels
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 10000

theorem off_count (u n w z : ℕ) :
    (firstFiber u n w z).card ≤ (Fresh.ownerPairs u w (2^n) z).card := by
  refine card_le_card_of_injOn (fun x => (x.1.val,encode n x.2)) ?_ ?_
  · intro x h
    obtain ⟨off,e⟩ := (mem_filter.mp h).2
    exact mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_erase.mpr ⟨off,mem_range.mpr x.1.isLt⟩,mem_range.mpr (small n x.2)⟩,e⟩
  intro x _ y _ h
  exact Prod.ext (Fin.ext (Prod.mk.inj h).1) (faithful n (Prod.mk.inj h).2)

theorem lag_count (x d z : ℕ) :
    (Reentry.fiber x d z).card ≤ (Fresh.fiber (x*2^d) (2^d) z).card := by
  refine card_le_card_of_injOn (fun v => x*2^d + encode d v) ?_ ?_
  · intro v h
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.le_add_right _ _,
      Nat.add_lt_add_left (small d v) _⟩,(mem_filter.mp h).2⟩
  intro v _ w _ h
  exact faithful d (Nat.add_left_cancel h)

theorem off_rate (u n w z : ℕ) :
    (1 / ((u-1 : ℕ) : ℚ)) * ((firstFiber u n w z).card / (2:ℚ)^n) ≤
      Local.fresh u w n z / 2048 := by
  refine le_trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (off_count u n w z)) (by positivity))
    (by positivity)) ?_
  unfold Local.fresh
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,div_right_comm (2048 * _),
    mul_div_cancel_left₀ _ (by norm_num : (2048:ℚ) ≠ 0)]
  rw [div_mul_div_comm,one_mul]

theorem lag_rate (d : Leg) :
    d.mass ≤ Fresh.released (d.src*2^(d.start-d.finish)) (d.start-d.finish) d.dst / 2048 := by
  unfold Fresh.released
  rw [div_right_comm,mul_div_cancel_left₀ _ (by norm_num : (2048:ℚ) ≠ 0)]
  unfold Leg.mass
  split
  · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (lag_count _ _ _)) (by positivity)
  positivity

variable {L : Type} {u : ℕ} (hw : u ≤ 2049) (o : Fin u) (B : Finset L)

structure Visit (E : Finset (Tape45 u)) (n b z y : ℕ) : Prop where
  times : n ≤ b
  stop : b ≤ 45
  atSite : ∀ x ∈ E, ((walk45 hw x).site n).val = z
  common : ∀ x ∈ E, ∀ v ∈ E, ∀ i, n ≤ i → i < b →
    (walk45 hw x).dir i = (walk45 hw v).dir i
  exit : ∀ x ∈ E, ((walk45 hw x).site b).val = y

variable {D E : Finset (Tape45 u)} {n b z y : ℕ} {M : ℚ} {l : L}

theorem on_fresh (sub : E ⊆ D) (v : Visit hw E n b z y)
    (old : tapeBound hw o B l .fresh D M) :
    tapeBound hw o B l (.released b y) E
      (M * (Local.fresh u o.val n z / 2048 / 2^(b-n))) := by
  obtain ⟨outside,rfl,off⟩ := old
  have first := tape_first (omitSite := o.val) Prod.fst
    (initial45 hw (le_refl 45) D (1 / ((u-1 : ℕ) : ℚ)) (by positivity))
    sub v.times v.stop (fun _ _ => rfl)
    (fun x hx eq => off x (sub hx) (Fin.ext eq)) v.atSite v.common
  refine And.intro v.exit ?_
  rw [unitMass,if_neg outside,one_mul]
  intro V hv h
  refine (first V hv h).trans ?_
  have eq : b = n + (b-n) := (Nat.add_sub_of_le v.times).symm
  have le := div_le_div_of_nonneg_right (off_rate u n o.val z)
    (show (0:ℚ) ≤ 2^(b-n) by positivity)
  rw [mul_div_assoc,← div_mul_eq_div_div,← pow_add,← eq] at le
  exact le

theorem on_release (d : Leg) (sub : E ⊆ D) (v : Visit hw E d.start b d.dst y)
    (old : tapeBound hw o B l (.released d.finish d.src) D M)
    (pos : 0 ≤ M) (live : d.live) :
    tapeBound hw o B l (.released b y) E
      (M * (Fresh.released (d.src*2^(d.start-d.finish)) (d.start-d.finish) d.dst /
         2048 / 2^(b-d.start))) := by
  have next := tape_leg d old.2 sub live v.times v.stop
    (fun x hx => old.1 x (sub hx)) v.atSite v.common
  refine And.intro v.exit ?_
  intro V hv h
  exact (next V hv h).trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (lag_rate d) (by positivity)) pos)
end
noncomputable section
open Finset Contacts Donor
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 10000

variable {I S L X : Type} [Fintype S] [Fintype L] [DecidableEq L] [DecidableEq X]
    {u n : ℕ} (hw : u ≤ 2049) (o : Fin u) (B : Finset L) (tape : I → L → Tape45 u)

omit [Fintype L] [DecidableEq L] in
theorem vacant (l : L) (d : Last) (M p : ℚ) (D : Finset (Tape45 u))
    (pos : 0 ≤ p) (old : tapeBound hw o B l d D M) (b y : ℕ) :
    tapeBound hw o B l (.released b y) ∅ (M*p) := by
  have nn : 0 ≤ M := le_trans (sum_nonneg fun _ _ => (tapeLaw hw o B).pos l _)
    ((tapeLaw hw o B).total l d M D old)
  refine ⟨by simp,?_⟩
  intro V sub _
  rw [subset_empty.mp sub,sum_empty,zero_mul]
  exact mul_nonneg nn pos

omit [Fintype L] in
theorem sample_source {Y : Type} (f : I → L → Y) (F : Finset I) (l : L) (y : Y)
    (h : y ∈ projection f F l) : ∃ j ∈ F, f j l = y := mem_image.mp h

theorem trace_of_steps (v : Fin n → Records S L X) (pick : Fin n → I → L)
    (date site : Fin n → ℕ) (state : ℕ → I → S) (last : ℕ → I → L → Last)
    (s : S) (b : L → Last) (D : Finset I)
    (start : ∀ i ∈ D, state 0 i = s ∧ last 0 i = b)
    (advance : ∀ t : Fin n, ∀ i ∈ D,
      state (t.val+1) i = (v t).next (state t.val i) (pick t i) ∧
      last (t.val+1) i = Function.update (last t.val i) (pick t i)
        (.released (date t) (site t)))
    (step : ∀ t : Fin n, ∀ i ∈ D, let l := pick t i
      (v t).cost (state t.val i) l ≠ 0 ∧
      ∀ E F : Finset (Tape45 u), F ⊆ E →
        (∀ y ∈ F, ∃ j ∈ D, pick t j = l ∧ tape j l = y) →
        ∀ M, tapeBound hw o B l (last t.val i l) E M →
          tapeBound hw o B l (.released (date t) (site t)) F
            (M * (v t).cost (state t.val i) l))
    (recover : ∀ i ∈ D, ∀ j ∈ D, tape i = tape j →
      (∀ t, pick t i = pick t j) → i = j) :
    follows (tapeLaw hw o B) tape (((List.ofFn v).map Records.contact).map raw) s b D := by
  induction n generalizing s b D state last with
  | zero =>
    rw [List.ofFn_zero,List.map_nil,List.map_nil,follows]
    exact fun i hi j hj eq => recover i hi j hj eq fun t => Fin.elim0 t
  | succ n ih =>
    rw [List.ofFn_succ,List.map_cons,List.map_cons,follows]
    refine ⟨pick 0,?_⟩
    intro l
    let F := D.filter fun i => pick 0 i = l
    have sub : F ⊆ D := filter_subset _ _
    have key : ∀ i ∈ F, pick 0 i = l := fun _ h => (mem_filter.mp h).2
    constructor
    · intro zero
      apply eq_empty_of_forall_notMem
      intro i hi
      have h := (step 0 i (sub hi)).1
      simp only [Fin.val_zero,(start i (sub hi)).1,key i hi] at h
      exact h zero
    intro _
    refine ⟨.released (date 0) (site 0),?_,?_⟩
    · intro M old
      by_cases hf : F.Nonempty
      · obtain ⟨i,hi⟩ := hf
        have h := (step 0 i (sub hi)).2
        simp only [Fin.val_zero,(start i (sub hi)).1,(start i (sub hi)).2,key i hi] at h
        apply h _ _ (project_subset tape sub l) _ M old
        intro y hy
        obtain ⟨j,hj,rfl⟩ := sample_source tape F l y hy
        exact ⟨j,sub hj,key j hj,rfl⟩
      have empty : projection tape F l = ∅ := by simp [projection,not_nonempty_iff_eq_empty.mp hf]
      change (tapeLaw hw o B).cap l (.released (date 0) (site 0)) (projection tape F l) (M * (v 0).cost s l)
      rw [empty]
      exact vacant hw o B l _ _ _ _ ((v 0).hc s l) old _ _
    apply ih (fun t => v t.succ) (fun t => pick t.succ) (fun t => date t.succ)
      (fun t => site t.succ) (fun n => state (n+1)) (fun n => last (n+1))
    · intro i hi
      have h := advance 0 i (sub hi)
      simp only [Fin.val_zero,(start i (sub hi)).1,(start i (sub hi)).2,key i hi] at h
      exact h
    · exact fun t i hi => advance t.succ i (sub hi)
    · intro t i hi
      obtain ⟨nz,h⟩ := step t.succ i (sub hi)
      refine ⟨nz,fun E G le src => h E G le ?_⟩
      intro y hy
      obtain ⟨j,hj,eq,hj'⟩ := src y hy
      exact ⟨j,sub hj,eq,hj'⟩
    intro i hi j hj eq same
    exact recover i (sub hi) j (sub hj) eq
      (Fin.cases ((key i hi).trans (key j hj).symm) same)
end
noncomputable section
open Finset Contacts Donor Contacts.Labels
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 10000

variable {L : Type} {u : ℕ} (hw : u ≤ 2049) (o : Fin u) (B : Finset L)
variable {D E : Finset (Tape45 u)} {n b z y : ℕ} {M : ℚ} {l : L}

theorem extend_run (sub : E ⊆ D) (v : Visit hw E n b z y)
    (old : tapeBound hw o B l (.released n z) D M) :
    tapeBound hw o B l (.released b y) E (M * (1 / 2^(b-n))) := by
  refine And.intro v.exit ?_
  have h := tape_advance old.2 sub v.times v.stop (fun _ => ()) {()}
    (fun _ _ => mem_singleton_self _)
    (fun x hx x' hx' _ => ⟨rfl,v.common x hx x' hx'⟩)
  rw [card_singleton,Nat.cast_one] at h
  exact h

def numerator (u w n z : ℕ) : Last → ℚ
  | .fresh => Local.fresh u w n z
  | .released s a => Fresh.released (a*2^(n-s)) (n-s) z

def earlier (n : ℕ) : Last → Prop
  | .fresh => True
  | .released s _ => s < n

theorem next_position {d : Last} (sub : E ⊆ D) (v : Visit hw E n b z y)
    (prev : earlier n d) (old : tapeBound hw o B l d D M) :
    tapeBound hw o B l (.released b y) E (M * (numerator u o.val n z d / 2048 / 2^(b-n))) := by
  cases d with
  | fresh => exact on_fresh hw o B sub v old
  | released s a =>
    have pos : 0 ≤ M := le_trans (sum_nonneg fun _ _ => (tapeLaw hw o B).pos l _)
      ((tapeLaw hw o B).total l (.released s a) _ D old)
    exact on_release hw o B ⟨s,n,a,z⟩ sub v old pos prev

theorem raise_rate {d : Last} {r p : ℚ} (old : tapeBound hw o B l d D M)
    (next : tapeBound hw o B l (.released b y) E (M * r)) (le : r ≤ p) :
    tapeBound hw o B l (.released b y) E (M * p) := by
  have pos : 0 ≤ M := le_trans (sum_nonneg fun _ _ => (tapeLaw hw o B).pos l _)
    ((tapeLaw hw o B).total l d _ D old)
  exact ⟨next.1,fun V hv same => (next.2 V hv same).trans (mul_le_mul_of_nonneg_left le pos)⟩
end
noncomputable section
open Finset Donor
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 10000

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
noncomputable section
open Finset Contacts Donor
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000

variable {I X : Type} [Fintype I] [Fintype X] [DecidableEq X] {n q u : ℕ}
    (hw : u ≤ 2049) (o : Fin u) (B : Finset (Fin q)) (tape : I → Fin q → Tape45 u)
    (a : Fin n → Request I (Fin q) X) (D : Finset I)
    (date site : X → ℕ)

def quoted (v : Request I (Fin q) X) (s : Ledger I (Fin q) X) (l : Fin q) :=
  v.localFee s l + (s.1.val l).elim 0 v.extra

theorem schedule_matching (width : 2 ≤ u)
    (stamp : X → ℕ) (time : ∀ t, stamp (a t).key = t.val)
    (same : ∀ i ∈ D, ∀ l, (tape i l).1 = o ↔ l ∈ B)
    (recover : ∀ i ∈ D, ∀ j ∈ D, tape i = tape j →
      (∀ t, (a t).pick i = (a t).pick j) → i = j)
    (step : ∀ t : Fin n, ∀ i ∈ D, let l := (a t).pick i
      let s := seen a D t.val i
      let d := release date site (initial o B) s l
      (∑ j, (a t).localFee s j) ≤ (a t).base ∧
      ∀ E F : Finset (Tape45 u), F ⊆ E →
        (∀ y ∈ F, ∃ j ∈ D, (a t).pick j = l ∧ tape j l = y) →
        ∀ M, tapeBound hw o B l d E M →
          tapeBound hw o B l (.released (date (a t).key) (site (a t).key)) F
            (M * quoted (a t) s l)) :
    (D.card : ℚ) / Fintype.card (Fin q → Tape45 u) ≤
      share u q B.card * matchTotal (fun t => (a t).record.contact) univ := by
  let _ : Fintype (Donor.History (Fin q) X) := by
    unfold Donor.History
    infer_instance
  refine record_matching hw width o B tape (fun t => (a t).record)
    (Donor.History.blank,D) univ D same ?_ (request_reachable a stamp D time)
  refine trace_of_steps hw o B tape _ (fun t => (a t).pick) (fun t => date (a t).key)
    (fun t => site (a t).key) (seen a D)
    (fun t i => release date site (initial o B) (seen a D t i)) _ _ _
    (fun i _ => ⟨rfl,release_start a D date site _ i⟩)
    (fun t i _ => ⟨seen_step a D t i,release_step a D date site _ stamp time t i⟩) ?_ recover
  intro t i hi
  obtain ⟨h,pay⟩ := step t i hi
  dsimp only
  rw [Request.charge _ _ _ h]
  refine ⟨?_,pay⟩
  let prev := fun k => release date site (initial o B) (seen a D k i)
  have next (r : Fin n) : prev (r.val+1) =
      Function.update (prev r.val) ((a r).pick i)
        (.released (date (a r).key) (site (a r).key)) :=
    release_step a D date site _ stamp time r i
  refine charge_ne hw o B width (tape i) (same i hi) (fun r => (a r).pick i)
    prev (fun r => quoted (a r) (seen a D r.val i) ((a r).pick i))
    (release_start a D date site _ i) ?_ ?_ t
  · intro r l ne
    rw [next,Function.update_of_ne ne]
  intro r
  dsimp only
  rw [next,Function.update_self]
  refine (step r i hi).2 _ _ (Subset.refl _) ?_
  intro y hy
  exact ⟨i,hi,rfl,(mem_singleton.mp hy).symm⟩
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Prefix
