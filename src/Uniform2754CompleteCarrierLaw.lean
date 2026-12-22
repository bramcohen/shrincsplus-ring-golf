import Uniform2754CompleteMirrorPools
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Coins.Account.FirstUse
open PhysicalRanks Paired Wide.Repair.Hybrid

variable {t h d : ℕ} {y : Site} {r : Tape} {D : Finset Seed}

def bucket (h d : ℕ) (f : ℕ → Reentry.Event) :=
  if d=h then (f h).central=true else f d=.depart

def slice (t : ℕ) (y : Site) (r : Tape) (h d : ℕ) :=
  carriers t y r (bucket h d)

def cost (h d : ℕ) := (2:ℚ)^46 / 2^(min h (d+1))

def account (t h d : ℕ) : Account :=
  if d=h then .ordinary (.center (cost h d)) else .ordinary (.gone (t+d+1) (cost h d))

theorem departs {a w : Contacts.Path} (e : Reentry.event a w d=.depart) :
    a.site (d+1)=Sibling w d := by
  rw [Reentry.event,emit] at e
  split_ifs at e
  rename_i eq ne
  rw [a.follows,eq,Sibling]
  have : a.dir d = !w.dir d := by cases x : a.dir d <;> cases y : w.dir d <;> simp_all
  rw [this]

theorem bucketCover (a w : Contacts.Path) (h : ℕ) (eq : a.site t=w.site t) :
    ∃ d ≤ h,bucket h d (fun i => Reentry.event a w (t+i)) := by
  induction h with
  | zero =>
    refine ⟨0,le_rfl,?_⟩
    rw [bucket,if_pos rfl]
    exact (startEq ..).mpr eq
  | succ h ih =>
    obtain ⟨d,le,hx⟩ := ih
    by_cases e : d=h
    · subst d
      rw [bucket,if_pos rfl] at hx
      have same := (startEq ..).mp hx
      by_cases q : a.dir (t+h)=w.dir (t+h)
      · refine ⟨h+1,le_rfl,?_⟩
        rw [bucket,if_pos rfl]
        apply (startEq ..).mpr
        rw [←Nat.add_assoc,a.follows,w.follows,same,q]
      refine ⟨h,by omega,?_⟩
      simp [bucket,Reentry.event,emit,same,q]
    exact ⟨d,by omega,by simpa [bucket,e,show d≠h+1 by omega] using hx⟩

theorem sliceCover (t h : ℕ) (y : Site) (r a : Tape) :
    ∃ d ≤ h,atCut t y a ∈ slice t y r h d := by
  obtain ⟨d,le,hx⟩ := bucketCover (t:=t) (play (atCut t y a))
    (play (atCut t y r)) h (by rw [atCutSite,atCutSite])
  exact ⟨d,le,mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ a,hx⟩)⟩

theorem sliceFacts {x : Seed} (hx : x ∈ slice t y r h d) :
    let w := play (atCut t y r)
    (play x).site t=y ∧ (d=h → (play x).site (t+h)=w.site (t+h)) ∧
      (d≠h → (play x).site (t+d+1)=Sibling w (t+d)) := by
  rw [slice,carriers,mem_image] at hx
  obtain ⟨a,ha,rfl⟩ := hx
  have p := (mem_filter.mp ha).2
  unfold bucket history at p
  refine ⟨atCutSite _,fun e => ?_,fun e => ?_⟩
  · rw [if_pos e] at p
    exact (startEq ..).mp p
  rw [if_neg e] at p
  exact departs p

theorem anchor {x : Site} (last : t+d ≤ 36) (small : d ≤ 11)
    (base : ∀ v∈D,(play v).site t=y)
    (dest : ∀ v∈D,(play v).site (t+d)=x) :
    Sparse play blank D (t+d) ((2:ℚ)^46 / 2^d) := by
  have src := freeSource (d:=t) (S:=D) (by omega)
    (fun v hv u hu => (base v hv).trans (base u hu).symm)
  have h := Partial.pin src (Subset.refl _) (by omega : t ≤ t+d) (by omega) base dest
  apply sparseMono play h (Subset.refl _)
  rw [Nat.add_sub_cancel_left,←mul_one_div]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [min_eq_right small] using rate (le_refl d) (by omega)

theorem sliceReady (stop : t+h ≤ 36) (short : h ≤ 3) (le : d ≤ h) :
    ready (play (atCut t y r)) (t+h) (slice t y r h d) (account t h d) := by
  intro U sub
  have a (x) (hx : x∈U) := sliceFacts (sub hx)
  have base (x) (hx : x∈U) := (a x hx).1
  unfold account cost
  split
  next eq =>
    rw [min_eq_left (by omega : h ≤ d+1)]
    have dest (x) (hx : x∈U) := (a x hx).2.1 eq
    exact ⟨anchor stop (by omega) base dest,dest⟩
  next ne =>
    rw [min_eq_right (by omega : d+1 ≤ h)]
    let w := play (atCut t y r)
    have dest (x) (hx : x∈U) : (play x).site (t+(d+1)) = Sibling w (t+d) :=
      (a x hx).2.2 ne
    refine ⟨by omega,by omega,anchor (by omega) (by omega) base dest,
      fun x hx z hz => (dest x hx).trans (dest z hz).symm,?_⟩
    intro x hx
    change Released (play x) w (t+d+1) 2
    unfold Released
    rw [show (play x).site (t+d+1) = Sibling w (t+d) from dest x hx,Sibling,w.follows]
    cases u : w.dir (t+d)
    · exact ⟨1,by simp [step,Geometry.same],by decide,by decide,by decide⟩
    exact ⟨-1,by simp [step,Geometry.same],by decide,by decide,by decide⟩

theorem sliceHot {x : Seed} (short : h ≤ 3) (le : d ≤ h)
    (hx : x ∈ slice t y r h d) :
    (play x).site (t+h) = (play (atCut t y r)).site (t+h) ↔ (account t h d).hot=true := by
  unfold account
  split
  next e => exact iff_of_true ((sliceFacts hx).2.1 e) rfl
  next e =>
    let w := play (atCut t y r)
    have a : dormant (play x) w (t+d) := by
      unfold dormant
      rw [(sliceFacts hx).2.2 e]
      exact (frame w (t+d)).zeroSite
    have off := dormantCold (h:=h-(d+1)) a (by omega)
    rw [show t+d+1+(h-(d+1))=t+h by omega] at off
    exact iff_of_false off Bool.false_ne_true

theorem sliceInvariant (t h d : ℕ) (y y' : Site) (r : Tape) :
    (slice t y' (mirror t r) h d).card=(slice t y r h d).card :=
  carrierCard t y y' r (bucket h d)

#print axioms sliceCover
#print axioms sliceReady
#print axioms sliceHot

theorem costTotal (short : h ≤ 3) : (∑ d∈range (h+1),cost h d) = 2^46 := by
  interval_cases h <;> decide +kernel

theorem sliceLe (stop : t+h ≤ 36) (short : h ≤ 3) (le : d ≤ h) :
    ((slice t y r h d).card:ℚ) ≤ cost h d := by
  have a := sliceReady (y:=y) (r:=r) stop short le _ (Subset.refl _)
  unfold account at a
  split at a
  · exact sparseCount a.1
  exact sparseCount a.2.sparse

theorem sliceCard (stop : t+h ≤ 36) (short : h ≤ 3) (le : d ≤ h) :
    ((slice t y r h d).card:ℚ) = cost h d := by
  have sub : univ.image (atCut t y) ⊆ (range (h+1)).biUnion (slice t y r h) := by
    intro x hx
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    obtain ⟨e,lo,hx⟩ := sliceCover t h y r a
    exact mem_biUnion.mpr ⟨e,mem_range.mpr (by omega),hx⟩
  have total := (card_le_card sub).trans card_biUnion_le
  rw [card_image_of_injective _ (atCutInj ..),card_univ] at total
  have eq : Fintype.card Tape = 2^46 := by simp [Tape]
  rw [eq] at total
  have lower : (2:ℚ)^46 ≤ ∑ e∈range (h+1),((slice t y r h e).card:ℚ) := by exact_mod_cast total
  apply le_antisymm (sliceLe stop short le)
  by_contra! lt
  have strict : (∑ e∈range (h+1),((slice t y r h e).card:ℚ)) < ∑ e∈range (h+1),cost h e :=
    sum_lt_sum (fun e he => sliceLe stop short (Nat.le_of_lt_succ (mem_range.mp he)))
      ⟨d,mem_range.mpr (by omega),lt⟩
  exact (lower.trans_lt strict).ne (costTotal short).symm


theorem afterExit {x : Seed} {u : ℕ} (short : h ≤ 3) (du : d < u) (uh : u ≤ h)
    (hx : x ∈ slice t y r h d) :
    (play x).site (t+u) ≠ (play (atCut t y r)).site (t+u) := by
  let w := play (atCut t y r)
  have a : dormant (play x) w (t+d) := by
    unfold dormant
    rw [(sliceFacts hx).2.2 (by omega)]
    exact (frame w (t+d)).zeroSite
  have off := dormantCold (h:=u-(d+1)) a (by omega)
  rw [show t+d+1+(u-(d+1))=t+u by omega] at off
  exact off

theorem sliceDisjoint {u : ℕ} (short : h ≤ 3) (du : d < u) (uh : u ≤ h) :
    Disjoint (slice t y r h d) (slice t y r h u) := by
  apply disjoint_left.mpr
  intro x hx hu
  apply afterExit short du uh hx
  by_cases eq : u=h
  · subst u
    exact (sliceFacts hu).2.1 rfl
  rw [slice,carriers,mem_image] at hu
  obtain ⟨a,ha,rfl⟩ := hu
  have p := (mem_filter.mp ha).2
  rw [bucket,if_neg eq] at p
  apply (startEq ..).mp
  unfold history Reentry.event at p
  rw [p]
  rfl

theorem expected (stop : t+h ≤ 36) (short : h ≤ 3) (y : Site) (r : Tape) (f : ℕ → ℚ) :
    (∑ d∈range (h+1), ((slice t y r h d).card:ℚ) * f d) / 2^46 =
      ∑ d∈range (h+1), f d / 2^(min h (d+1)) := by
  rw [sum_div]
  apply sum_congr rfl
  intro d hd
  rw [sliceCard stop short (Nat.le_of_lt_succ (mem_range.mp hd)),cost]
  ring

#print axioms expected
#print axioms sliceDisjoint
#print axioms sliceCard

end Coins.Account.FirstUse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
