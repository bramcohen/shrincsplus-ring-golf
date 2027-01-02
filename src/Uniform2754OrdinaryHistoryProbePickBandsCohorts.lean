import Uniform2754OrdinaryHistoryProbePickBandsMono
import Uniform2754OrdinaryHistoryProbePickAdjEarlyPoint
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

section
section
namespace Seam.Assignment
open Signed

open Paired Paired.History2754Arrival
variable {H : Type} [DecidableEq H] {u b : ℕ} {g : H → Status}


open Reentry.Partial Reentry.Partial.Flex
open Reentry.Partial.Flex.Wide.History2754.Witness.Repeated


theorem pricedPool (hu : Width u) (h : regularSend g)
    (dom : Paired.History2754Arrival.domain b g) (un : Paired.History2754Arrival.unique g)
    (S : Finset H) (pool : ∀ x ∈ S,earlyPool g x)
    (i j : H → ℕ) (w t : ℕ) (low : ∀ x ∈ S,28 ≤ i x) (hi : ∀ x ∈ S,i x < 36)
    (depth : ∀ x ∈ S,j x ≤ 8) (whenOld : ∀ x ∈ S,4*w + 11 ≤ i x+1)
    (active : (S.filter (recentAt w g)).card ≤ t) (full : t ≤ S.card)
    (f : ℕ → ℚ) (pos : ∀ i,0 ≤ f i) :
    (∑ x ∈ S.powerset,(∏ y ∈ x,2048 * startCost u b (i y) (j y) (g y))*f x.card) ≤
      tier S.card t (min t (6-w)) f := by
  let B := S.filter (extraAt w g)
  let T := S.filter (recentAt w g)
  have marks : B ⊆ T := by
    intro x hx
    obtain ⟨sx,a,wa,k,e⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨sx,a,k,2,true,e,wa⟩
  have few : B.card ≤ min t (6-w) :=
    le_min ((card_le_card marks).trans active) (tagCount un w S pool)
  have unit (x : H) (hx : x ∈ S) :=
    earlyPoint hu h dom x (pool x hx) (i x) (j x) w (low x hx) (hi x hx)
      (depth x hx) (whenOld x hx)
  refine gradedBound (filter_subset _ _) marks few active (min_le_left _ _) full ?_ ?_ ?_ ?_ f pos
  · intro x _
    apply mul_nonneg (by norm_num)
    cases g x <;> simp only [startCost,startPin,siteRate] <;> (try split) <;> positivity
  · intro x hx
    exact (unit x hx).trans (by split_ifs <;> norm_num)
  · intro x hx nx
    have no : ¬ extraAt w g x := fun p => nx (mem_filter.mpr ⟨hx,p⟩)
    exact (unit x hx).trans (by rw [if_neg no];split <;> norm_num)
  intro x hx nx
  have no : ¬ extraAt w g x := fun p => nx (marks (mem_filter.mpr ⟨hx,p⟩))
  have old : ¬ recentAt w g x := fun p => nx (mem_filter.mpr ⟨hx,p⟩)
  exact (unit x hx).trans_eq (by rw [if_neg no,if_neg old])

end Seam.Assignment
end

namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

structure Well (b : ℕ) (g : H → Status) : Prop where
  ready : Paired.History2754Arrival.domain b g
  marks : Paired.History2754Arrival.unique g
  plain : Assignment.regularSend g

theorem wellRoots (K : Finset H) : Well 0 (Paired.rootGroup K) := by
  refine ⟨?_,rootsUnique K,Assignment.plainRoots K⟩
  intro j
  unfold Paired.rootGroup
  split <;> exact True.intro

theorem wellStep {g : H → Status} (old : Well b g)
    (r : H → Run) (mem : r ∈ Wide.available u b g) :
    Well (b+1) (afterwards b g defer (Choice.plain ∘ r)) := by
  let a : Paired.Labeling ∅ H := default
  have absent (j : H) : Paired.role a j = none := by
    unfold Paired.role
    exact dif_neg fun ⟨x,_⟩ => notMem_empty x.1.val x.1.property
  let f : Fin 4 → Bool := fun _ => false
  have pick (j : H) :
      ∃ i : Fin (Paired.offers (g j) u b f (Paired.role a j)).length,
        (Paired.offers (g j) u b f (Paired.role a j)).get i = Choice.plain (r j) := by
    apply List.mem_iff_get.mp
    rw [absent,Paired.offers]
    exact List.mem_map.mpr ⟨r j,List.mem_toFinset.mp (Fintype.mem_piFinset.mp mem j),rfl⟩
  choose i hi using pick
  have hp : Paired.picked (g:=g) (u:=u) (b:=b) (f:=f) (l:=Paired.role a) i =
      Choice.plain ∘ r := funext hi
  refine ⟨?_,?_,Assignment.keepPlain old.plain b r _⟩
  · rw [← hp]
    exact Paired.History2754Arrival.next old.ready i
  rw [← hp]
  exact retainUnique (a:=a) old.ready old.marks i

end Seam.PhysicalSum.Bands
namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

abbrev Bound (H : Type) := ℕ → ℕ → (H → Status) → ℚ

def localBound (u k : ℕ) (d : Fin 4) (C : RowCost H) (j : Band) (Q : Bound H) :=
  (∀ a g, Well 7 g → directRun u k d C j 0 a g ≤ Q 7 a g) ∧
  (∀ b : Fin 11,b.val < 7 → ∀ a g,Well b.val g →
    priced g u k b ∅ (fun r => Q (b.val+1) (max a (Paired.History2754Arrival.count g r))
      (afterwards b.val g defer r)) ≤ Q b.val a g)

theorem prefixBound {d : Fin 4} {C : RowCost H} {j : Band} {Q : Bound H}
    (cert : localBound u k d C j Q)
    (p : ℕ) (length : p ≤ 7) (a : ℕ) (g : H → Status) (valid : Well (7-p) g) :
    directRun u k d C j p a g ≤ Q (7-p) a g := by
  induction p generalizing a g with
  | zero => exact cert.1 a g valid
  | succ p ih =>
    let b : Fin 11 := ⟨7-(p+1),by omega⟩
    have small : b.val < 7 := by dsimp only [b];omega
    rw [directRun]
    refine le_trans ?_ (cert.2 b small a g valid)
    refine pricedMono _ _ _ _ _ _ _ fun r hr _ => ?_
    have step := wellStep (b:=b.val) valid r hr
    rw [show b.val+1 = 7-p by dsimp only [b];omega] at step ⊢
    exact ih (by omega) _ _ step

theorem rootBound {d : Fin 4} {C : RowCost H} {j : Band} {Q : Bound H}
    (direct : j.val < 3) (cert : localBound u k d C j Q) :
    root u k d C j ≤ Paired.normalized u false (fun _ _ _ => Q 0 0) := by
  unfold root Paired.normalized Paired.numerator
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun K _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
  change run u k d C j 7 0 false false (Paired.rootGroup K) ≤ Q 0 0 (Paired.rootGroup K)
  rw [directEq direct]
  exact prefixBound cert 7 (by decide) 0 _ (wellRoots K)

end Seam.PhysicalSum.Bands
namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

theorem darkRank (b : Fin 11) :
    History2754.coeff b (fun _ : H => Choice.plain .dark) ∅ = 0 := by
  have no (z : H → Fin (radix b.val)) (t : Fin (radix b.val)) :
      ¬ matchesMask b.val ∅ (fun _ => Choice.plain .dark) z t := by
    intro m
    obtain ⟨j,hj⟩ := (m 0).mpr (notMem_empty _)
    norm_num [Choice.run,Run.atom,Paths.offerAt,Paths.select] at hj
  rw [← rankOnce]
  simp only [avg,Masks.ind,if_neg (no _ _),sum_const_zero,zero_div]

theorem emptyRoots (u k : ℕ) (d : Fin 4) (C : RowCost H) (j : Band) (a : ℕ) :
    directRun u k d C j 7 a (Paired.rootGroup ∅) = 0 := by
  rw [directRun]
  unfold priced
  refine sum_eq_zero fun r hr => ?_
  have off : r = fun _ => .dark := by
    funext x
    have mem := List.mem_toFinset.mp (Fintype.mem_piFinset.mp hr x)
    have em : Paired.rootGroup (∅ : Finset H) x = .pending := by simp [Paired.rootGroup]
    rw [em] at mem
    have one : Paired.menu .pending u (7-(6+1)) = [.dark] := rfl
    rw [one] at mem
    exact List.mem_singleton.mp mem
  rw [transition,off]
  simp only [Function.comp_def,darkRank,mul_zero,zero_mul]

end Seam.PhysicalSum.Bands
namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

def rootMix (u n : ℕ) (q : ℕ → ℚ) :=
  (∑ i ∈ range (n+1),(n.choose i:ℚ)*(((u-1:ℕ):ℚ)^(n-i)*q i))/(u:ℚ)^n

theorem rootCompare (u : ℕ) (Q : Finset H → ℚ) (q : ℕ → ℚ)
    (cap : ∀ K,Q K ≤ q K.card) :
    (∑ K : Finset H,(((u-1:ℕ):ℚ)^(Fintype.card H-K.card))*Q K)/(u:ℚ)^Fintype.card H ≤
      rootMix u (Fintype.card H) q := by
  unfold rootMix
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [←powerset_univ]
  have mem : ∀ K ∈ (univ : Finset H).powerset,K.card ∈ range (Fintype.card H+1) :=
    fun K _ => mem_range.mpr (Nat.lt_succ_of_le (card_le_univ K))
  rw [←sum_fiberwise_of_maps_to mem]
  refine sum_le_sum fun i _ => ?_
  have eq : ((univ : Finset H).powerset.filter fun K => K.card=i) = powersetCard i univ := by
    ext K
    simp only [mem_filter,mem_powerset,mem_powersetCard]
  rw [eq]
  have upper (K : Finset H) (h : K ∈ powersetCard i univ) :=
    mul_le_mul_of_nonneg_left (cap K) (by positivity : 0 ≤ ((u-1:ℕ):ℚ)^(Fintype.card H-K.card))
  apply le_trans (sum_le_sum upper)
  apply le_of_eq
  calc
    _ = ∑ _K ∈ powersetCard i (univ : Finset H), ((u-1:ℕ):ℚ)^(Fintype.card H-i)*q i := by
      refine sum_congr rfl fun K h => ?_
      rw [(mem_powersetCard.mp h).2]
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_powersetCard,card_univ]

end Seam.PhysicalSum.Bands
namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

def RootClaim (u k : ℕ) (d : Fin 4) (C : RowCost H) (j : Band) (q : ℕ → ℚ) :=
  ∃ Q,localBound u k d C j Q ∧ 0 ≤ q 0 ∧
     ∀ K : Finset H,K.Nonempty → Q 0 0 (Paired.rootGroup K) ≤ q K.card

theorem binomial {j : Band} (direct : j.val < 3) {d : Fin 4} {C : RowCost H}
    {q : ℕ → ℚ} (cert : RootClaim u k d C j q) :
    root u k d C j ≤ rootMix u (Fintype.card H) q := by
  obtain ⟨Q,bound,nn,init⟩ := cert
  unfold root Paired.normalized Paired.numerator
  change (∑ K : Finset H, (((u-1:ℕ):ℚ)^(Fintype.card H-K.card))*run u k d C j 7 0 false false (Paired.rootGroup K))/(u:ℚ)^Fintype.card H ≤ _
  apply rootCompare
  intro K
  rw [directEq direct]
  by_cases h : K.Nonempty
  · exact (prefixBound bound 7 (by decide) 0 (Paired.rootGroup K) (wellRoots K)).trans (init K h)
  rw [not_nonempty_iff_eq_empty.mp h,emptyRoots,card_empty]
  exact nn

theorem directRateBound {C : Costs} {j : Band} (direct : j.val < 3)
    (q : Fin 3 → ℕ → Fin 4 → ℕ → ℚ)
    (cert : ∀ k n, 3 ≤ n → n ≤ 28 → ∀ d,
      RootClaim (Event.width k) 26 d (C k n d) j (q k n d)) :
    tableCost (bill C 26 j) ≤ tableCost (fun k i =>
      if i.val+1 ≤ 2 then 0 else ∑ d : Fin 4, Load.unitCap k *
        rootMix (Event.width k) (i.val+1) (q k (i.val+1) d)) := by
  apply tableMono
  intro k i
  unfold bill
  split
  · exact le_rfl
  refine sum_le_sum fun d _ => mul_le_mul_of_nonneg_left ?_ (Load.capPos k)
  have p := binomial direct (cert k (i.val+1) (by omega) (by omega) d)
  rw [Fintype.card_fin] at p
  exact p

end Seam.PhysicalSum.Bands
end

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

end Cohorts
end Seam.PhysicalSum.Bands
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
