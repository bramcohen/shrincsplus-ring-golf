import Uniform2754OrdinaryHistoryProbePickBandsWell
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

namespace Cohorts
variable {g : H → Status} {r : H → Run}


def live (g : H → Status) := univ.filter (fun j => (g j).live=true)
def entered (g : H → Status) (r : H → Run) :=
  univ.filter fun j => (g j).live=false ∧ r j ≠ .dark
def released (w : ℕ) (g : H → Status) :=
  univ.filter fun j => ∃ i a m,g j = .released w i a m
def moved (b : ℕ) (g : H → Status) (r : H → Run) :=
  afterwards b g defer (Choice.plain ∘ r)

theorem activeLive (mem : r ∈ Wide.available u b g) {j : H} (h : j ∈ live g) :
    r j ≠ .dark := by
  have hr := List.mem_toFinset.mp (Fintype.mem_piFinset.mp mem j)
  rw [Paired.menu,if_pos (mem_filter.mp h).2] at hr
  intro dark
  rw [dark] at hr
  exact (by decide +kernel : Run.dark ∉ rootRuns) hr

theorem movedOff (j : H) (off : r j = .dark) :
    moved b g r j = g j := by
  simp only [moved,afterwards,Status.after,Function.comp_apply,Choice.shape,off,if_true]

theorem origin (old : Well b g) (j : H) :
    j ∉ released b g := by
  intro p
  obtain ⟨i,a,m,e⟩ := (mem_filter.mp p).2
  have h := old.ready j
  rw [e] at h
  exact (Nat.lt_irrefl b) h.1

theorem retained (w : ℕ) (earlier : w < b) :
    released w (moved b g r) = released w g \ entered g r := by
  ext j
  by_cases h : r j = .dark
  · simp [released,entered,h,movedOff (b:=b) (g:=g) j h]
  have off : j ∉ released w (moved b g r) := by
    intro p
    obtain ⟨i,a,m,e⟩ := (mem_filter.mp p).2
    unfold moved afterwards Status.after at e
    split_ifs at e
    all_goals first | contradiction | exact h ‹_› | exact (Nat.ne_of_gt earlier) (Status.released.inj e).1
  simp only [off,mem_sdiff,false_iff,not_and,not_not]
  intro p
  obtain ⟨i,a,m,e⟩ := (mem_filter.mp p).2
  exact mem_filter.mpr ⟨mem_univ _,by rw [e];rfl,h⟩

#print axioms retained
end Cohorts
end Seam.PhysicalSum.Bands
namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

namespace Cohorts
variable {g : H → Status} {r : H → Run}


theorem allActive (h : Well b g) (mem : r ∈ Wide.available u b g) :
    live (moved b g r) ∪ released b (moved b g r) = live g ∪ entered g r := by
  ext j
  by_cases off : r j = .dark
  · have notOld : j ∉ live g := fun a => activeLive mem a off
    have keptLive : j ∉ live (moved b g r) := by
      simpa only [live,mem_filter,movedOff (b:=b) (g:=g) j off] using notOld
    have born : j ∉ released b (moved b g r) := by
      simpa only [released,mem_filter,movedOff (b:=b) (g:=g) j off] using origin h j
    simp [keptLive,born,notOld,entered,off]
  have active : j ∈ live g ∪ entered g r := by
    cases e : (g j).live <;> simp [live,entered,e,off]
  rw [iff_true_intro active,iff_true,mem_union]
  simp only [live,released,mem_filter,mem_univ,true_and]
  unfold moved afterwards Status.after
  split_ifs
  · exact (off ‹_›).elim
  · exact .inl rfl
  exact .inr ⟨_,_,_,rfl⟩

theorem separate (g : H → Status) (w : ℕ) :
    Disjoint (live g) (released w g) := by
  refine disjoint_left.mpr fun j a z => ?_
  obtain ⟨i,k,m,e⟩ := (mem_filter.mp z).2
  have p := (mem_filter.mp a).2
  rw [e] at p
  contradiction

theorem latest (h : Well b g) (mem : r ∈ Wide.available u b g) :
    (released b (moved b g r)).card =
      (live g).card + activations g r - (live (moved b g r)).card := by
  have sep : Disjoint (live g) (entered g r) := by
    refine disjoint_left.mpr fun j a z => ?_
    have p := (mem_filter.mp a).2
    rw [(mem_filter.mp z).2.1] at p
    contradiction
  have len := congrArg Finset.card (allActive h mem)
  rw [card_union_of_disjoint (separate ..),card_union_of_disjoint sep] at len
  change _ = (live g).card + (entered g r).card - _
  omega

#print axioms latest
end Cohorts
end Seam.PhysicalSum.Bands
namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

namespace Cohorts
variable {g : H → Status} {r : H → Run}


theorem fail (j : H) (on : r j ≠ .dark)
    (dead : (g j).rate u b (r j).first = 0) (ix : Fin 11) (e : ix.val=b) (m : Mask) :
    transition g u ix m r = 0 := by
  subst b
  rw [transition,←sends]
  refine mul_eq_zero_of_left (prod_eq_zero (mem_univ j) ?_) _
  simp only [Paired.cost,Choice.shape,if_neg on,dead,zero_mul,zero_div]

theorem lastRetained (old : Well b g) (ix : Fin 11) (e : ix.val=b) (m : Mask)
    (ok : transition g u ix m r ≠ 0) (w : ℕ) (age : w+1=b) :
    released w (moved b g r) = released w g := by
  rw [retained w (by omega)]
  refine sdiff_eq_self_of_disjoint (disjoint_left.mpr fun j z s => ?_)
  obtain ⟨i,a,v,h⟩ := (mem_filter.mp z).2
  exact ok (fail j (mem_filter.mp s).2.2
    (by rw [h];exact Assignment.nextDark (by omega)) ix e m)

theorem restricted (old : Well b g) (ix : Fin 11) (e : ix.val=b) (m : Mask)
    (ok : transition g u ix m r ≠ 0) (w : ℕ) (age : w+2=b)
    (j : H) (born : j ∈ released w g) (joins : j ∈ entered g r) :
    2 ≤ (r j).first := by
  by_contra! early
  obtain ⟨i,a,v,h⟩ := (mem_filter.mp born).2
  exact ok (fail j (mem_filter.mp joins).2.2
    (Assignment.twoLate old.plain h (by omega) early) ix e m)

#print axioms restricted
end Cohorts
end Seam.PhysicalSum.Bands
namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

namespace Cohorts
variable {g : H → Status} {r : H → Run}


def layer (b age : ℕ) (g : H → Status) :=
  if age ≤ b then released (b-age) g else ∅

structure Counts where
  lit : ℕ
  one : ℕ
  two : ℕ
  three : ℕ
  deriving DecidableEq

def state (b : ℕ) (g : H → Status) : Counts :=
  ⟨(live g).card,(layer b 1 g).card,(layer b 2 g).card,(layer b 3 g).card⟩

def late (b : ℕ) (g : H → Status) (r : H → Run) :=
  (entered g r ∩ layer b 2 g).card

def Counts.advance (s : Counts) (j total t : ℕ) : Counts :=
  ⟨j,s.lit+total-j,s.one,s.two-t⟩

theorem updated (valid : Well b g) (mem : r ∈ Wide.available u b g)
    (ix : Fin 11) (e : ix.val=b) (m : Mask) (ok : transition g u ix m r ≠ 0) :
    state (b+1) (moved b g r) =
      (state b g).advance (live (moved b g r)).card (activations g r) (late b g r) := by
  have first : layer (b+1) 1 (moved b g r) = released b (moved b g r) := by
    simp [layer]
  have second : layer (b+1) 2 (moved b g r) = layer b 1 g := by
    by_cases h : 1 ≤ b
    · rw [layer,layer,if_pos (by omega),if_pos h,show b+1-2=b-1 by omega]
      exact lastRetained valid ix e m ok _ (by omega)
    rw [layer,layer,if_neg (by omega),if_neg h]
  have third : layer (b+1) 3 (moved b g r) = layer b 2 g \ entered g r := by
    by_cases h : 2 ≤ b
    · rw [layer,layer,if_pos (by omega),if_pos h,show b+1-3=b-2 by omega]
      exact retained _ (by omega)
    rw [layer,layer,if_neg (by omega),if_neg h,empty_sdiff]
  simp only [state,Counts.advance,late,first,second,third,latest valid mem,card_sdiff]

#print axioms updated
end Cohorts
end Seam.PhysicalSum.Bands
namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

namespace Cohorts
variable {g : H → Status} {r : H → Run}


abbrev Weight := ℕ → ℕ → Counts → ℚ

def roll (g : H → Status) (u k : ℕ) (b : Fin 11) (m : Mask)
    (value : ℕ → ℕ → ℕ → ℚ) :=
  ∑ r ∈ Wide.available u b.val g,transition g u b m r *
    (if activations g r < k then
      value (live (moved b.val g r)).card (activations g r) (late b.val g r)
    else 0)

theorem follows (b : Fin 11) (valid : Well b.val g) (u k : ℕ) (m : Mask)
    (value : Counts → ℕ → ℚ) :
    priced g u k b m (fun y => value (state (b.val+1) (afterwards b.val g defer y))
      (Paired.History2754Arrival.count g y)) =
      roll g u k b m (fun j n t => value ((state b.val g).advance j n t) n) := by
  unfold priced roll
  refine sum_congr rfl fun r hr => ?_
  by_cases ok : transition g u b m r=0
  · rw [ok,zero_mul,zero_mul]
  have eq := updated valid hr b rfl m ok
  simp only [moved] at eq ⊢
  rw [eq]

theorem stable (K : Finset H) :
    state 0 (Paired.rootGroup K) = ⟨K.card,0,0,0⟩ := by
  have eq : live (Paired.rootGroup K) = K := by
    ext j
    simp only [live,mem_filter,mem_univ,true_and]
    by_cases h : j ∈ K <;> simp [Paired.rootGroup,h,Status.live]
  simp [state,layer,eq]

#print axioms follows
end Cohorts
end Seam.PhysicalSum.Bands
namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

namespace Cohorts
variable {g : H → Status} {r : H → Run}


structure Certificate (u k : ℕ) (d : Fin 4) (C : RowCost H) (j : Band) (q : ℕ → ℚ) where
  value : Weight
  empty : 0 ≤ q 0
  init : ∀ n, 0 < n → n ≤ Fintype.card H → value 0 0 ⟨n,0,0,0⟩ ≤ q n
  finish : ∀ a g, Well 7 g → directRun u k d C j 0 a g ≤ value 7 a (state 7 g)
  step : ∀ b : Fin 11,b.val < 7 → ∀ a (g : H → Status),Well b.val g →
    roll g u k b ∅ (fun l n t => value (b.val+1) (max a n) ((state b.val g).advance l n t)) ≤
      value b.val a (state b.val g)

theorem rootClaim {d : Fin 4} {C : RowCost H} {j : Band} {q : ℕ → ℚ}
    (p : Certificate u k d C j q) : RootClaim u k d C j q := by
  refine ⟨fun b a g => p.value b a (state b g),⟨p.finish,?_⟩,p.empty,?_⟩
  · intro b hb a g valid
    have e := follows b valid u k ∅ (fun s n => p.value (b.val+1) (max a n) s)
    exact e.trans_le (p.step b hb a g valid)
  intro K h
  dsimp only
  rw [stable]
  exact p.init _ (card_pos.mpr h) (card_le_univ K)

#print axioms rootClaim
end Cohorts
end Seam.PhysicalSum.Bands
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
