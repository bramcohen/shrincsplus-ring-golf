import Uniform2754LateAliveProfile
import Uniform2754ChainLateProofCensus
/-!
Release records for buckets that are merely alive (danieljperry-c1, survival route, steps A-C).

`prior k j x b` (`Uniform2754ChainLateProofFirst.lean`) is the first-failure event: every date
before `j` is served (`Direct` or `Immediate`) and date `j` is not.  The survival fold needs a
label for buckets that are only **alive** at `j`.  Everything in the record construction carries
over except one step: `canonical` uses `noLast` (not `Direct` at `j`) to rule out a departure at
`j + 1`, which is what `Population.unique` records.  So an alive bucket gets an `AliveRecord`,
which is a `Population` without `unique`, and each lane may name its own owner.

* (A) `Alive`, `alive_of_prior`, `selectScheduleAlive` (the schedule needs only the alive prefix).
* (B) `canonicalAlive`: every lane has an `Exit` for some owner; the `r = j + 1` branch that
  `canonical` closes by contradiction becomes a departure owned by the lane itself.
* (C) `AliveRecord`, `recordedAlive`, `replayAllAlive`, `realizeAlive`: an alive bucket lies in
  the history of a sound record.
* (D) `AliveRecord.profile` (via `Alive.profileOf`), `Population.toAlive`, and `aliveRec`, which
  on `prior` buckets is the region representative, so its label is the census label
  (`aliveRec_prior`), and on other alive buckets is a sound record containing the bucket
  (`aliveRec_alive`).

New file only; nothing upstream changes.  Complete proof.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

namespace Alive

/-! ### (A) Alive buckets and their schedules -/

/-- Alive at `j`: every earlier date is served. -/
def Alive (k : Fin 3) (j : ℕ) (x : Ticket) (b : Bucket n) : Prop :=
  j < 44 ∧ ∀ t < j, served k x b t

theorem alive_of_prior {b : Bucket n} (h : prior k j x b) : Alive k j x b :=
  ⟨h.1, h.2.2.2⟩

theorem selectOneAlive {b : Bucket n} (h : Alive k j x b) (t : Fin j) :
    ∃ a, selected k x b t.val a := by
  by_cases e : Direct (Event.tapes k b) (Event.path k x) (Event.digits ∘ b) (Event.digits x) t.val
  · rcases e with ⟨i,hi⟩ | ⟨i,hi,cost⟩
    · exact ⟨.inl (i,true),hi,by simp⟩
    · exact ⟨.inl (i,false),hi,fun _ => cost⟩
  have imm := (h.2 t.val t.isLt).resolve_left e
  unfold Immediate at imm
  choose p hp using imm
  exact ⟨.inr p,e,hp⟩

theorem selectScheduleAlive {b : Bucket n} (h : Alive k j x b) :
    ∃ a : Schedule n j, ∀ t, selected k x b t.val (a t) :=
  Classical.axiomOfChoice (selectOneAlive h)

/-! ### (B) Exits without the failure at `j` -/

variable {a : Schedule n j} {b : Bucket n}

theorem canonicalAlive (ok : ∀ t, selected k x b t.val (a t)) (fallback i : Fin n) :
    ∃ o : Fin n, ∃ z : Exit k x b a o i, stopped k x a i (b i) z.stopAt := by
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
      obtain ⟨bit,site⟩ := nearDeparture k x (b i) j (r-1) prev nz
      rw [eq] at site
      have g : releasedAt k x j b i i r (if bit then 1 else -1) :=
        ⟨by omega,hi,by split <;> decide,by split <;> decide,diff,site,fun _ _ => rfl⟩
      exact ⟨i, .gone r _ g (fun t w => (top t w).trans lo),lo,hi,pre,fun _ => diff⟩
    · have pre (t : ℕ) (l : anchor a i ≤ t) (u : t ≤ j+1) : together k x (b i) t :=
        Classical.byContradiction fun z => bad ⟨t,l,u,z⟩
      exact ⟨i, .follow (pre _ up le_rfl),up,le_rfl,fun t l u => pre t l u.le,
        fun e => (lt_irrefl _ e).elim⟩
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
    exact ⟨i, .unused off clear,eq.le,Nat.zero_le _,fun t _ lt => (Nat.not_lt_zero _ lt).elim,
      fun _ => c⟩
  obtain ⟨d,lo,hi,site,unique⟩ := Logged.release ok fallback hit
  exact ⟨_, .gone _ d ⟨hit.valid.1,up,lo,hi,c,site,unique⟩ top,
    le_rfl,up,fun _ l u => (l.not_gt u).elim,fun _ => c⟩

/-! ### (C) Release records -/

/-- A `Population` without `unique`: what an alive bucket can carry. -/
structure AliveRecord (k : Fin 3) (n j : ℕ) (x : Ticket) where
  H : Fin n → Ticket → Prop
  R : Finset (Fin n)
  U : Finset (Fin n)
  C : Finset (Fin n)
  disjoint : Disjoint U R
  separate : Disjoint C (R ∪ U)
  all : ∀ a, a ∈ R ∪ U ∪ C
  r : Fin n → ℕ
  d : Fin n → ℤ
  valid : ∀ a ∈ R, 1 ≤ r a ∧ r a ≤ j+1 ∧ -4 ≤ d a ∧ d a ≤ 4
  site : ∀ a ∈ R, ∀ y, H a y → (releaseFrame (Event.path k x) j (r a)).atSite 0
     ((Event.path k y).site (r a)) (d a)

def AliveRecord.sound (v : AliveRecord k n j x) :=
  ∀ y, history v.H y → ∀ t < j, served k x y t

def AliveRecord.profile (v : AliveRecord k n j x) : Profile := profileOf n v.C v.R v.r v.d j

def _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Population.toAlive
    (v : Population k n j x) : AliveRecord k n j x :=
  ⟨v.H, v.R, v.U, v.C, v.disjoint, v.separate, v.all, v.r, v.d, v.valid, v.site⟩

theorem toAlive_profile (v : Population k n j x) :
    v.toAlive.profile = (exactSnapshot v).profile := (profile_eq v).symm

def recordedAlive (o : Fin n → Fin n) (s : ∀ i, Exit k x b a (o i) i) : AliveRecord k n j x where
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

theorem replayAllAlive (o : Fin n → Fin n) (s : ∀ i, Exit k x b a (o i) i)
    (ok : ∀ t, selected k x b t.val (a t)) {y : Bucket n}
    (e : ∀ i, (s i).H (y i)) (t : Fin j) : served k x y t.val := by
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

/-- **An alive bucket lies in the history of a sound release record.** -/
theorem realizeAlive (hn : 0 < n) (h : Alive k j x b) :
    ∃ v : AliveRecord k n j x, history v.H b ∧ v.sound := by
  obtain ⟨a,ok⟩ := selectScheduleAlive h
  choose o s _ using fun i => canonicalAlive ok ⟨0,hn⟩ i
  refine ⟨recordedAlive o s, fun i => (s i).self, ?_⟩
  intro y e t ht
  exact replayAllAlive o s ok e ⟨t,ht⟩

/-! ### (D) One record per alive bucket, agreeing with the census on `prior` buckets -/

variable (k : Fin 3) (x : Ticket) (hn : 0 < n) (hj : j < 44)

def aliveRec (b : Bucket n) : AliveRecord k n j x :=
  if prior k j x b then
    (representative k hn hj x (history (physicalPop k x hn hj b).H)).toAlive
  else if h : Alive k j x b then (realizeAlive hn h).choose
  else (coarse k x j hn hj fun _ => none).toAlive

/-- On a first-failure bucket the record's label is the census label of its region. -/
theorem aliveRec_prior {b : Bucket n} (h : prior k j x b) :
    (aliveRec k x hn hj b).profile =
      regionLabel k hn hj x (history (physicalPop k x hn hj b).H) := by
  rw [aliveRec, if_pos h, toAlive_profile]
  rfl

/-- On every alive bucket the record is sound and contains the bucket. -/
theorem aliveRec_alive {b : Bucket n} (h : Alive k j x b) :
    history (aliveRec k x hn hj b).H b ∧ (aliveRec k x hn hj b).sound := by
  by_cases p : prior k j x b
  · have m : history (physicalPop k x hn hj b).H ∈ regions k hn hj x :=
      mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ b, p⟩)
    have rep := represents k hn hj x m
    have self : history (physicalPop k x hn hj b).H b := by
      unfold physicalPop
      rw [dif_pos p]
      exact (realize hn p).choose_spec.1
    rw [aliveRec, if_pos p]
    refine ⟨?_, fun y e t ht => rep.2 y e t ht⟩
    change history (representative k hn hj x _).H b
    rw [rep.1]
    exact self
  · rw [aliveRec, if_neg p, dif_pos h]
    exact (realizeAlive hn h).choose_spec

#print axioms canonicalAlive
#print axioms realizeAlive
#print axioms aliveRec_prior
#print axioms aliveRec_alive

end Alive
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
