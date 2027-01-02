import Uniform2752InteriorBandRankRule
import Uniform2752InteriorBandLastRecord
import Uniform2752InteriorBandRankAmount

open scoped Classical
set_option autoImplicit false

/-! Build a Rule from simultaneous local bounds at extendible prefixes.
No conditional probability and no rate on a dead prefix are required. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Labels
open Finset
noncomputable section
set_option maxHeartbeats 800000

namespace Replay
variable {ι Λ Ω : Type} [Fintype Λ] {S : Finset ι} {cost : ι → ℚ}
    {rank : ι → ℕ} {label : Ω → ι → Λ} {need : Ω → ι → ℚ}

def agrees (S : Finset ι) (rank : ι → ℕ) (y : ι) (f g : ι → Λ) :=
  ∀ z ∈ S, rank z < rank y → f z = g z

def Budget (S : Finset ι) (rank : ι → ℕ) (cost : ι → ℚ)
    (label : Ω → ι → Λ) (need : Ω → ι → ℚ) (y : ι) (f : ι → Λ) (w : Λ → ℚ) :=
  (∀ l, 0 ≤ w l) ∧ StepBound w (cost y) ∧
    ∀ x, agrees S rank y f (label x) → need x y ≤ w (label x y)

/-- The continuation type Ω can be empty, even at a valid configuration. -/
def Live (S : Finset ι) (rank : ι → ℕ) (cost : ι → ℚ)
    (label : Ω → ι → Λ) (need : Ω → ι → ℚ) :=
  ∀ y ∈ S, ∀ f, (∃ x, agrees S rank y f (label x)) →
    ∃ w, Budget S rank cost label need y f w

def mask (S : Finset ι) (rank : ι → ℕ) (fallback : Λ) (y : ι) (f : ι → Λ) :=
  fun z => if z ∈ S ∧ rank z < rank y then f z else fallback

theorem build (fallback : Λ) (inj : Set.InjOn rank S) (pos : ∀ y ∈ S, 0 ≤ cost y)
    (live : Live S rank cost label need) :
    ∃ r : Rule S cost Λ, ∀ x y, y ∈ S → need x y ≤ r.rate y (label x) (label x y) := by
  have all : ∀ y, ∀ f : ι → Λ, ∃ w : Λ → ℚ,
      y ∈ S → Budget S rank cost label need y f w := by
    intro y f
    by_cases hy : y ∈ S
    · by_cases ext : ∃ x, agrees S rank y f (label x)
      · obtain ⟨w,hw⟩ := live y hy f ext
        exact ⟨w,fun _ => hw⟩
      exact ⟨fun _ => 0,fun _ => ⟨fun _ => le_rfl,
        Or.inl ⟨fallback,pos y hy,fun _ _ => rfl⟩,
        fun x hx => (ext ⟨x,hx⟩).elim⟩⟩
    exact ⟨fun _ => 0,fun h => (hy h).elim⟩
  choose w hw using all
  let cut := mask S rank fallback
  refine ⟨⟨rank,inj,fun y f => w y (cut y f),?_,
    fun y hy f => (hw y (cut y f) hy).1,pos,
    fun y hy f => (hw y (cut y f) hy).2.1⟩,?_⟩
  · intro y _ f g same
    apply congrArg (w y)
    funext z
    unfold cut mask
    split
    · rename_i hz
      exact same z hz.1 hz.2
    · rfl
  · intro x y hy
    apply (hw y (cut y (label x)) hy).2.2 x
    intro z hz earlier
    simp [cut,mask,hz,earlier]

theorem forced {y : ι} {f : ι → Λ} (l : Λ) (one : cost y = 1)
    (same : ∀ x, agrees S rank y f (label x) → label x y = l)
    (unit : ∀ x, agrees S rank y f (label x) → need x y ≤ 1) :
    ∃ w, Budget S rank cost label need y f w := by
  refine ⟨fun a => if a = l then 1 else 0,?_,Or.inl ⟨l,?_,?_⟩,?_⟩
  · intro a
    change (0 : ℚ) ≤ if a = l then 1 else 0
    split
    · exact zero_le_one
    · exact le_rfl
  · simp [one]
  · intro a ha; exact if_neg ha
  · intro x hx; simpa [same x hx] using unit x hx

#print axioms build
#print axioms forced
end Replay
end
end Short2755.Primary.RootGame.Alias29.Contacts.Labels

/-! A prefix determines the most recent occurrence of each label.
Two distinct labels cannot claim the same released record. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Labels.Replay
open Finset
noncomputable section

variable {ι Λ : Type} {S : Finset ι} {rank : ι → ℕ} {y : ι} {f g : ι → Λ}

def past (S : Finset ι) (rank : ι → ℕ) (y : ι) (f : ι → Λ) (l : Λ) :=
  S.filter fun x => rank x < rank y ∧ f x = l

def latest (S : Finset ι) (rank : ι → ℕ) (y : ι) (f : ι → Λ) (l : Λ) : Option ι :=
  if h : (past S rank y f l).Nonempty then
    some (Classical.choose (exists_max_image (past S rank y f l) rank h))
  else none

theorem latest_agrees (pre : agrees S rank y f g) (l : Λ) :
    latest S rank y f l = latest S rank y g l := by
  have eq : past S rank y f l = past S rank y g l := by
    ext x
    simp only [past,mem_filter]
    exact ⟨fun ⟨hx,lt,e⟩ => ⟨hx,lt,(pre x hx lt).symm.trans e⟩,
      fun ⟨hx,lt,e⟩ => ⟨hx,lt,(pre x hx lt).trans e⟩⟩
  exact congrArg (fun t : Finset ι =>
    if h : t.Nonempty then some (Classical.choose (exists_max_image t rank h))
    else none) eq

theorem latest_spec {l : Λ} {x : ι} (h : latest S rank y f l = some x) :
    x ∈ S ∧ rank x < rank y ∧ f x = l ∧
      ∀ z ∈ S, rank x < rank z → rank z < rank y → f z ≠ l := by
  unfold latest at h
  split at h
  · rename_i has
    obtain rfl := Option.some.inj h
    obtain ⟨mem,top⟩ := Classical.choose_spec (exists_max_image (past S rank y f l) rank has)
    obtain ⟨inS,lt,lab⟩ := mem_filter.mp mem
    exact ⟨inS,lt,lab,fun z hz gt low e =>
      gt.not_ge (top z (mem_filter.mpr ⟨hz,low,e⟩))⟩
  · contradiction

theorem latest_none {l : Λ} :
    latest S rank y f l = none ↔ ∀ x ∈ S, rank x < rank y → f x ≠ l := by
  unfold latest
  split
  · rename_i h
    obtain ⟨x,hx⟩ := h
    obtain ⟨mem,lt,e⟩ := mem_filter.mp hx
    exact iff_of_false (by simp) (fun bad => bad x mem lt e)
  · rename_i h
    exact iff_of_true rfl (fun x hx lt e => h ⟨x,mem_filter.mpr ⟨hx,lt,e⟩⟩)

theorem latest_unique {l m : Λ} {x : ι}
    (a : latest S rank y f l = some x) (b : latest S rank y f m = some x) : l = m :=
  (latest_spec a).2.2.1.symm.trans (latest_spec b).2.2.1

theorem latest_eq {l : Λ} {x : ι} (inj : Set.InjOn rank S)
    (mem : x ∈ S) (lt : rank x < rank y) (lab : f x = l)
    (last : ∀ z ∈ S, rank x < rank z → rank z < rank y → f z ≠ l) :
    latest S rank y f l = some x := by
  cases e : latest S rank y f l with
  | none => exact ((latest_none.mp e) x mem lt lab).elim
  | some a =>
    obtain ⟨ha,low,eq,top⟩ := latest_spec e
    rcases lt_trichotomy (rank a) (rank x) with h|h|h
    · exact (top x mem h lt lab).elim
    · exact congrArg some (inj ha mem h)
    · exact (last a ha h low eq).elim

#print axioms latest_agrees
#print axioms latest_spec
#print axioms latest_none
#print axioms latest_unique
#print axioms latest_eq
end
end Short2755.Primary.RootGame.Alias29.Contacts.Labels.Replay

/-! Build the matching directly from the prefix function. A marker
can supply only the next contact on its own label. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model.Plan
open Finset Labels.Replay
noncomputable section
variable {ι ρ Λ : Type} [LinearOrder ρ] {M : Model ι ρ} {I : Finset ρ}
    {p : M.Plan I}

def fromLatest (rank : ι → ℕ) (inj : Set.InjOn rank p.present)
    (f : ι → Λ) (heads : Finset ι) (sub : heads ⊆ p.present) (tail : ι → ι)
    (prev : ∀ y ∈ heads, latest p.present rank y f (f y) = some (tail y)) : p.Records Λ where
  rank := rank
  unique := inj
  label := f
  heads := heads
  sub := sub
  tail := tail
  earlier y hy := (latest_spec (prev y hy)).2.1
  same y hy := (latest_spec (prev y hy)).2.2.1
  last y hy := (latest_spec (prev y hy)).2.2.2

theorem Records.replay (r : p.Records Λ)
    (root : ∀ y ∈ r.heads, ∃ t ∈ I, M.root (r.tail y) = some t ∧
      r.tail y ∈ p.terms t ∧ M.allowed t y)
    {y : ι} (hy : y ∈ r.heads) {f : ι → Λ}
    (pre : agrees p.present r.rank y f r.label) :
    latest p.present r.rank y f (r.label y) = some (r.tail y) := by
  obtain ⟨t,ht,_,mem,_⟩ := root y hy
  rw [latest_agrees pre]
  exact latest_eq r.unique (mem_union_right _ (mem_biUnion.mpr ⟨t,ht,mem⟩))
    (r.earlier y hy) (r.same y hy) (r.last y hy)

#print axioms Records.replay
end
end Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model.Plan

/-! The prefix budget is needed simultaneously only for histories
with the same matching configuration and the same earlier labels. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model
open Finset
noncomputable section
set_option maxHeartbeats 1200000
variable {ι ρ : Type} [Fintype ι] [Fintype ρ] [LinearOrder ρ]
    {M : Model ι ρ} {H : ρ → ℚ} {P : ι → ℚ} {v : ρ}

open Labels
variable {Ω Λ : Type} [Fintype Λ] {I : Finset ρ} {b : ι → ℚ}

structure Histories (M : Model ι ρ) (I : Finset ρ) (Ω Λ : Type) where
  W : Finset Ω
  plan : Ω → M.Plan I
  src : ∀ x, (plan x).Sources
  base : Ω → ι → ℚ
  pos : ∀ x ∈ W, ∀ y, 0 ≤ base x y
  label : Ω → ι → Λ
  unique : ∀ x ∈ W, ∀ y ∈ W, (plan x).terms = (plan y).terms →
    (∀ j ∈ (plan x).present, label x j = label y j) → x = y

namespace Histories
variable (D : Histories M I Ω Λ)

def Ext (c : ρ → Conf ι) :=
  { z : Ω × Finset ι // z.1 ∈ D.W ∧ z.2 ⊆ (D.src z.1).heads ∧ c = (D.src z.1).config z.2 }

def labs (c : ρ → Conf ι) (z : D.Ext c) := D.label z.val.1

def need (c : ρ → Conf ι) (z : D.Ext c) (y : ι) : ℚ :=
  if y ∈ z.val.2 then 1 else D.base z.val.1 y

def amount :=
  ∑ x ∈ D.W, (∏ t ∈ I, M.κ t ((D.plan x).terms t)) *
    ∏ y ∈ (D.plan x).present, ((D.src x).charge y + D.base x y)

theorem replay (fallback : Λ) (h : M.Hyp H P) (b0 : ∀ y, 0 ≤ b y)
    (rank : (ρ → Conf ι) → ι → ℕ)
    (inj : ∀ c, M.ok I c → Set.InjOn (rank c) (M.U I c))
    (live : ∀ c, M.ok I c → Replay.Live (M.U I c) (rank c) (M.basic I b c)
      (D.labs c) (D.need c)) :
    ∃ a : M.Assignment I b Λ, D.amount ≤ a.amount := by
  have pos (c : ρ → Conf ι) : ∀ y ∈ M.U I c, 0 ≤ M.basic I b c y := by
    intro y _
    unfold basic
    split
    · exact div_nonneg (b0 y) h.B0.le
    · exact zero_le_one
  have get (c : ρ → Conf ι) (hc : M.ok I c) :=
    Replay.build fallback (inj c hc) (pos c) (live c hc)
  choose rule fit using get
  refine ⟨Rules.assign rule fallback, Rules.amount_bound rule fallback h D.W D.plan D.src
    D.base D.pos D.label D.unique ?_⟩
  intro x hx A sub c eq hc y hy
  exact fit c hc ⟨(x,A),hx,sub,eq⟩ y hy

#print axioms replay
end Histories
end
end Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model
