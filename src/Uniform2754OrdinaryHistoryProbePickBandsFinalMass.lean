import Uniform2754OrdinaryHistoryProbePickBandsDetail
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
section
section
section
namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

namespace Cohorts
variable {g : H → Status} {r : H → Run}


def pairedMixed (u : ℕ) (b : Fin 11) (m : Mask)
    (k total t : ℕ) (F : ℕ → ℕ → ℚ) :=
  evalPowers u b m 0 k total t (fun j => F j 0) +
    (evalPowers u b m 2 k total t (fun j => F j 1) -
      evalPowers u b m 0 k total t (fun j => F j 1))/2

def markSlice (g : H → Status) (u : ℕ) (b : Fin 11) (m : Mask) (S : Finset H)
    (F : ℕ → ℕ → ℚ) :=
  ∑ r ∈ (Wide.available u b.val g).filter (fun r => entered g r = S),
    whenPaid g u b m r * F (live (moved b.val g r)).card (sent r)

theorem tariffZero (g : H → Status) (r : H → Run)
    (h : Paired.has (Choice.plain ∘ r) 2) : tariff g r 0 = 0 := by
  obtain ⟨j,e⟩ := h
  have flag : (r j).wide=true := by
    simp only [Function.comp_apply,Choice.radius] at e
    split at e
    · assumption
    contradiction
  exact prod_eq_zero (mem_univ j) (by rw [if_pos flag,mul_zero])

theorem tariffBoth (g : H → Status) (r : H → Run)
    (h : ¬ Paired.has (Choice.plain ∘ r) 2) : tariff g r 0 = tariff g r 2 := by
  refine prod_congr rfl fun j _ => ?_
  have no : ¬ (r j).wide=true := fun e =>
    h ⟨j,by simp only [Function.comp_apply,Choice.radius,if_pos e]⟩
  rw [if_neg no,if_neg no]

theorem markSliceEq (u : ℕ) (b : Fin 11) (m : Mask)
    (S : Finset H) (sub : S ⊆ eligible b.val g) (F : ℕ → ℕ → ℚ) :
    markSlice g u b m S F =
      pairedMixed u b m (live g).card S.card (S ∩ layer b.val 2 g).card F := by
  unfold pairedMixed
  simp_rw [←powersEval u b m S sub,lineSum]
  rw [←sum_sub_distrib,sum_div,←sum_add_distrib,markSlice,sum_filter]
  refine sum_congr rfl fun r _ => ?_
  rw [cut,gateEq sub,whenPaid,unitTransition,sent]
  by_cases e : entered g r = S
  · by_cases v : allowed g b.val r
    · simp only [Masks.ind,e,v,and_self,if_true]
      split
      · rw [tariffZero g r ‹_›]
        ring
      rw [tariffBoth g r ‹_›]
      ring
    simp [Masks.ind,e,v]
  simp [Masks.ind,e]

#print axioms markSliceEq
end Cohorts
end Seam.PhysicalSum.Bands
end

namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

namespace Cohorts
variable {g : H → Status} {r : H → Run}


theorem majorCap {S : Finset H} {v : ℚ}
    (bound : ∀ j ∈ S,4096 * (g j).rate u b (high b (g j)) ≤ v) :
    major g u b S (unit S.card v) := by
  intro d
  calc
    _ ≤ ∑ _x ∈ powersetCard d S,v^d := by
      refine sum_le_sum fun x hx => ?_
      obtain ⟨sub,card⟩ := mem_powersetCard.mp hx
      have m := prod_le_prod (s:=x) (fun j _ => mul_nonneg (by norm_num : (0:ℚ) ≤ 4096)
        ((g j).ratePos u b (high b (g j)))) (fun j hj => bound j (sub hj))
      rw [prod_const,card] at m
      exact m
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_powersetCard,unit]

theorem markedRates (hu : Width u) (h : Well b g) (a : ℕ) :
    major g u b (marks b a g) (unit (marks b a g).card 4) ∧
    major g u b (layer b a g \ marks b a g) (unit (layer b a g \ marks b a g).card 2) := by
  have edge (j : H) (hj : j ∈ layer b a g) :
      4096 * (g j).rate u b (high b (g j)) ≤ if j ∈ marks b a g then 4 else 2 := by
    obtain ⟨ha,p⟩ : a ≤ b ∧ j ∈ released (b-a) g := by
      unfold layer at hj
      split at hj
      · exact ⟨‹_›,hj⟩
      exact (notMem_empty _ hj).elim
    obtain ⟨t,r,m,e⟩ := (mem_filter.mp p).2
    have notLive : (g j).live=false := by rw [e];rfl
    have price := Assignment.newRate (b:=b) hu h.plain (layer b a g) hj notLive (high b (g j))
    refine price.trans ?_
    split
    · rename_i recent
      have inMark : j ∈ marks b a g := by
        rw [marks,if_pos ha]
        refine mem_filter.mpr ⟨mem_univ _,?_⟩
        rcases mem_union.mp recent with s|s <;>
          obtain ⟨i,z⟩ := (mem_filter.mp s).2 <;> rw [e] at z <;>
          exact ⟨t,by rw [e,(Status.released.inj z).2.2.1,(Status.released.inj z).2.2.2]⟩
      rw [if_pos inMark]
    split <;> norm_num
  constructor
  · refine majorCap fun j hj => ?_
    exact (edge j (within b a g hj)).trans_eq (if_pos hj)
  refine majorCap fun j hj => ?_
  exact (edge j (mem_sdiff.mp hj).1).trans_eq (if_neg (mem_sdiff.mp hj).2)

#print axioms markedRates
end Cohorts
end Seam.PhysicalSum.Bands
namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

namespace Cohorts
variable {g : H → Status} {r : H → Run}


def dualScan (n p : ℕ) (f : ℕ → ℕ → ℚ) :=
  scan p (unit p 4) (fun t => scan (n-p) (unit (n-p) 2) (fun e => f (t+e) t))

theorem dualNN {n p : ℕ} {f : ℕ → ℕ → ℚ} (nn : ∀ i j,0 ≤ f i j) :
    0 ≤ dualScan n p f :=
  scanNN (fun _ => by unfold unit; positivity)
    (fun _ => scanNN (fun _ => by unfold unit; positivity) fun _ => nn ..)

theorem dualBound (hu : Width u) (h : Well b g) (a : ℕ)
    (f : ℕ → ℕ → ℚ) (nn : ∀ i j,0 ≤ f i j) (V : Finset H → ℚ)
    (up : ∀ S ∈ (layer b a g).powerset,V S ≤ f S.card (S ∩ marks b a g).card) :
    (∑ S ∈ (layer b a g).powerset,charge g u b S * V S) ≤
      dualScan (layer b a g).card (marks b a g).card f := by
  let A := marks b a g
  let B := layer b a g \ A
  have sep : Disjoint A B := disjoint_left.mpr fun _ h v => (mem_sdiff.mp v).2 h
  have sub := within b a g
  have union : A ∪ B = layer b a g := by
    ext j
    rw [mem_union,mem_sdiff]
    exact ⟨fun v => v.elim (fun q => sub q) And.left,
      fun q => by by_cases z : j∈A;exact .inl z;exact .inr ⟨q,z⟩⟩
  have pair := Assignment.subPairs sep (fun S => charge g u b S * V S)
  rw [union] at pair
  rw [pair]
  obtain ⟨ma,mb⟩ := markedRates hu h a
  unfold dualScan
  rw [←card_sdiff_of_subset sub]
  have eq (x : Finset H) (hx : x ∈ A.powerset) : (∑ y ∈ B.powerset,charge g u b (x ∪ y) * V (x ∪ y)) =
      charge g u b x * ∑ y ∈ B.powerset,charge g u b y * V (x ∪ y) := by
    rw [mul_sum]
    refine sum_congr rfl fun y hy => ?_
    unfold charge
    rw [prod_union (sep.mono (mem_powerset.mp hx) (mem_powerset.mp hy)),mul_assoc]
  calc
    _ = ∑ x ∈ A.powerset,charge g u b x *
        ∑ y ∈ B.powerset,charge g u b y * V (x ∪ y) := sum_congr rfl eq
    _ ≤ _ := by
      refine topScan ma (fun _ => scanNN (fun _ => by unfold unit;positivity) (fun _ => nn ..)) _ ?_
      intro x hx
      have dx := mem_powerset.mp hx
      refine topScan mb (fun _ => nn ..) _ ?_
      intro y hy
      have dy := mem_powerset.mp hy
      have member : x ∪ y ⊆ layer b a g := (union_subset_union dx dy).trans (subset_of_eq union)
      have inter : (x ∪ y) ∩ marks b a g = x := by
        ext z
        exact ⟨fun e => (mem_union.mp (mem_inter.mp e).1).resolve_right
          (fun v => disjoint_left.mp sep (mem_inter.mp e).2 (dy v)),
          fun e => mem_inter.mpr ⟨mem_union_left _ e,dx e⟩⟩
      have p := up _ (mem_powerset.mpr member)
      rw [inter,card_union_of_disjoint (sep.mono dx dy)] at p
      exact p

#print axioms dualBound
end Cohorts
end Seam.PhysicalSum.Bands
end

namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

namespace Cohorts
variable {g : H → Status} {r : H → Run}


abbrev Trace := ℕ → ℕ → ℕ → ℕ → ℕ → ℚ

def taggedRoll (g : H → Status) (u k : ℕ) (b : Fin 11) (m : Mask) (V : Trace) :=
  ∑ r ∈ Wide.available u b.val g,transition g u b m r *
    (if activations g r < k then
      V (live (moved b.val g r)).card (activations g r) (late b.val g r)
        (hits b.val g r) (sent r)
    else 0)

def byCount (g : H → Status) (u b : ℕ) (f : ℕ → ℕ → ℕ → ℚ) :=
  ∑ S ∈ (eligible b g).powerset,charge g u b S *
    f S.card (S ∩ layer b 2 g).card (S ∩ marks b 2 g).card

def mixedPrice (u k : ℕ) (b : Fin 11) (m : Mask) (live : ℕ)
    (V : Trace) (n t c : ℕ) :=
  if n<k then max 0 (pairedMixed u b m live n t (fun j z => V j n t c z)) else 0

theorem byMarks (b : Fin 11) (h : Well b.val g) (m : Mask) (u k : ℕ)
    (V : Trace) (pos : ∀ j n t c z,0 ≤ V j n t c z) :
    taggedRoll g u k b m V ≤ byCount g u b.val (mixedPrice u k b m (live g).card V) := by
  have mem : ∀ r ∈ Wide.available u b.val g, entered g r ∈ (univ : Finset (Finset H)) :=
    fun _ _ => mem_univ _
  unfold taggedRoll byCount
  rw [←sum_fiberwise_of_maps_to mem]
  conv_rhs =>
    rw [show (eligible b.val g).powerset = univ.filter (fun S => S ⊆ eligible b.val g) by ext; simp,sum_filter]
  refine sum_le_sum fun S _ => ?_
  by_cases sub : S ⊆ eligible b.val g
  · rw [if_pos sub,mixedPrice]
    by_cases small : S.card < k
    · rw [if_pos small]
      have nn : 0 ≤ charge g u b.val S :=
        prod_nonneg fun _ _ => mul_nonneg (by norm_num) (Status.ratePos ..)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right ..) nn)
      rw [←markSliceEq u b m S sub,markSlice,mul_sum]
      refine sum_le_sum fun r hr => ?_
      have e : entered g r=S := (mem_filter.mp hr).2
      have a : activations g r=S.card := congrArg Finset.card e
      rw [a,if_pos small,late,hits,e,←mul_assoc]
      exact mul_le_mul_of_nonneg_right (by rw [←e];exact upper b h m u r) (pos ..)
    rw [if_neg small,mul_zero]
    refine le_of_eq (sum_eq_zero fun r hr => ?_)
    have a : activations g r=S.card := congrArg Finset.card (show entered g r=S from (mem_filter.mp hr).2)
    rw [a,if_neg small,mul_zero]
  rw [if_neg sub]
  refine le_of_eq (sum_eq_zero fun r hr => ?_)
  have off : transition g u b m r=0 := by
    by_contra ok
    exact sub (by rw [←(mem_filter.mp hr).2];exact member (validRow b h m ok))
  rw [off,zero_mul]

#print axioms byMarks
end Cohorts
end Seam.PhysicalSum.Bands
end

namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

namespace Cohorts
variable {g : H → Status} {r : H → Run}


theorem markExpand (g : H → Status) (u b : ℕ) (f : ℕ → ℕ → ℕ → ℚ) :
    byCount g u b f =
      ∑ x ∈ (layer b 2 g).powerset,charge g u b x *
        ∑ y ∈ (layer b 3 g).powerset,charge g u b y *
          ∑ z ∈ (old g b).powerset,charge g u b z *
            f (x.card+y.card+z.card) x.card (x ∩ marks b 2 g).card := by
  unfold byCount eligible
  rw [Assignment.subPairs (disj b g).1]
  refine sum_congr rfl fun x hx => ?_
  rw [Assignment.subPairs (disj b g).2,mul_sum]
  refine sum_congr rfl fun y hy => ?_
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun z hz => ?_
  have dx := mem_powerset.mp hx
  have dy := mem_powerset.mp hy
  have dz := mem_powerset.mp hz
  have yz := (disj b g).2.mono dy dz
  have xyz := (disj b g).1.mono dx (union_subset_union dy dz)
  have eq : (x ∪ (y ∪ z)) ∩ layer b 2 g = x := by
    ext i
    constructor
    · intro h
      obtain ⟨v,l⟩ := mem_inter.mp h
      exact (mem_union.mp v).resolve_right (fun t =>
        disjoint_left.mp (disj b g).1 l (union_subset_union dy dz t))
    exact fun h => mem_inter.mpr ⟨mem_union_left _ h,dx h⟩
  have mark : (x ∪ (y ∪ z)) ∩ marks b 2 g = x ∩ marks b 2 g := by
    calc
      _ = ((x ∪ (y ∪ z)) ∩ layer b 2 g) ∩ marks b 2 g := by
        rw [inter_assoc,inter_eq_right.mpr (within b 2 g)]
      _ = _ := by rw [eq]
  rw [mark,eq,card_union_of_disjoint xyz,card_union_of_disjoint yz,←Nat.add_assoc]
  unfold charge
  rw [prod_union xyz,prod_union yz]
  ring


#print axioms markExpand
end Cohorts
end Seam.PhysicalSum.Bands
namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

namespace Cohorts
variable {g : H → Status} {r : H → Run}


def planned (S : Marked) (n : ℕ) (rate : ℚ) (f : ℕ → ℕ → ℕ → ℚ) :=
  dualScan S.base.two S.two fun i p =>
    dualScan S.base.three S.three fun j _ =>
      scan n (unit n rate) fun l => f (i+j+l) i p

theorem plannedBound (hu : Width u) (h : Well b g) {rate : ℚ} (on : 1 ≤ rate)
    (pend : 4096 * startRate u b ≤ rate) (f : ℕ → ℕ → ℕ → ℚ) (pos : ∀ i j z,0 ≤ f i j z) :
    byCount g u b f ≤ planned (detail b g) (old g b).card rate f := by
  have ordinary (i : ℕ) : 0 ≤ unit (old g b).card rate i := by
    have : 0 ≤ rate := le_trans (by norm_num) on
    unfold unit
    positivity
  rw [markExpand,planned]
  refine dualBound hu h 2 _ (fun _ _ =>
    dualNN fun _ _ => scanNN ordinary fun _ => pos ..) _ ?_
  intro x _
  refine dualBound hu h 3 _ (fun _ _ => scanNN ordinary fun _ => pos ..) _ ?_
  intro y _
  exact scanBound (oldMajor h on pend) (fun _ => pos ..)

def taggedEstimate (u k n : ℕ) (b : Fin 11) (m : Mask) (s : Marked) (V : Trace) :=
  planned s (n-s.base.size) (max 1 (4096*startRate u b.val)) (mixedPrice u k b m s.base.lit V)

theorem tagBound (hu : Width u) (b : Fin 11) (h : Well b.val g) (m : Mask) (k : ℕ)
    (V : Trace) (pos : ∀ j n t c z,0 ≤ V j n t c z) :
    taggedRoll g u k b m V ≤ taggedEstimate u k (Fintype.card H) b m (detail b.val g) V := by
  have eq : Fintype.card H - (detail b.val g).base.size = (old g b.val).card := by
    change Fintype.card H - (state b.val g).size = _
    have := countTotal g b.val
    omega
  rw [taggedEstimate,eq]
  refine (byMarks b h m u k V pos).trans (plannedBound hu h (le_max_left ..) (le_max_right ..) _ ?_)
  intro n t c
  unfold mixedPrice
  split
  · exact le_max_left ..
  exact le_rfl

#print axioms tagBound
end Cohorts
end Seam.PhysicalSum.Bands
end

namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

namespace Cohorts
variable {g : H → Status} {r : H → Run}


theorem taggedFollow (b : Fin 11) (h : Well b.val g) (u k a : ℕ)
    (next : ℕ → Marked → ℚ) :
    priced g u k b ∅ (fun y =>
      next (max a (Paired.History2754Arrival.count g y))
        (detail (b.val+1) (afterwards b.val g defer y))) =
      taggedRoll g u k b ∅ (fun j n t c z =>
        next (max a n) ((detail b.val g).step j n t c z)) := by
  unfold priced taggedRoll
  refine sum_congr rfl fun r hr => ?_
  by_cases ok : transition g u b ∅ r=0
  · rw [ok,zero_mul,zero_mul]
  have e := nextMarks h hr b rfl ∅ ok
  simp only [moved] at e ⊢
  rw [e]

def markedTotal (u k n : ℕ) (E : ℕ → Marked → ℚ) : ℕ → ℕ → Marked → ℚ
  | 0 => fun a s => max 0 (E a s)
  | p+1 => fun a s => max 0 (taggedEstimate u k n ⟨7-(p+1),by omega⟩ ∅ s
      (fun j m t c z => markedTotal u k n E p (max a m) (s.step j m t c z)))

def markedInitial (u k n : ℕ) (E : ℕ → Marked → ℚ) (i : ℕ) :=
  if i=0 then 0 else markedTotal u k n E 7 0 ⟨⟨i,0,0,0⟩,0,0,0⟩

theorem markedNN (u k n : ℕ) (E : ℕ → Marked → ℚ) (p a : ℕ) (s : Marked) :
    0 ≤ markedTotal u k n E p a s := by
  cases p <;> rw [markedTotal] <;> exact le_max_left ..

def TaggedTerminal (u k : ℕ) (d : Fin 4) (C : RowCost H) (j : Band) (E : ℕ → Marked → ℚ) :=
  ∀ a g, Well 7 g → directRun u k d C j 0 a g ≤ E a (detail 7 g)

theorem markedRoot (hu : Width u) {d : Fin 4} {C : RowCost H} {j : Band}
    {E : ℕ → Marked → ℚ} (cert : TaggedTerminal u k d C j E) :
    RootClaim u k d C j (markedInitial u k (Fintype.card H) E) := by
  let n := Fintype.card H
  let Q (b a : ℕ) (g : H → Status) := markedTotal u k n E (7-b) a (detail b g)
  refine ⟨Q,⟨?_,?_⟩,?_,?_⟩
  · intro a g h
    exact (cert a g h).trans (le_max_right ..)
  · intro b hb a g h
    let next := markedTotal u k n E (7-(b.val+1))
    apply (taggedFollow b h u k a next).trans_le
    refine (tagBound hu b h ∅ k _ (fun _ _ _ _ _ => markedNN ..)).trans ?_
    unfold Q
    conv_rhs => rw [show 7-b.val = 7-(b.val+1)+1 by omega,markedTotal]
    have eq : (⟨7-(7-(b.val+1)+1),by omega⟩ : Fin 11)=b := Fin.ext (by dsimp;omega)
    rw [eq]
    exact le_max_right ..
  · simp [markedInitial]
  intro K h
  have zero : detail 0 (Paired.rootGroup K) = ⟨⟨K.card,0,0,0⟩,0,0,0⟩ := by
    simp [detail,stable,marks]
  unfold Q
  rw [zero,markedInitial,if_neg (card_pos.mpr h).ne']

abbrev TaggedDeck := Fin 3 → ℕ → Fin 4 → ℕ → Marked → ℚ

def taggedRate (E : TaggedDeck) : Rates := fun k i =>
  if i.val+1 ≤ 2 then 0 else ∑ d : Fin 4, Load.unitCap k *
    rootMix (Event.width k) (i.val+1) (markedInitial (Event.width k) 26 (i.val+1) (E k (i.val+1) d))

theorem taggedBound (C : Costs) {j : Band} (direct : j.val < 3) (E : TaggedDeck)
    (cert : ∀ k n, 3 ≤ n → n ≤ 28 → ∀ d,
      TaggedTerminal (Event.width k) 26 d (C k n d) j (E k n d)) :
    tableCost (bill C 26 j) ≤ tableCost (taggedRate E) := by
  refine directRateBound direct (fun k n d => markedInitial (Event.width k) 26 n (E k n d)) ?_
  intro k n l hi d
  have hu : Width (Event.width k) := by fin_cases k <;> unfold Width <;> decide
  have p := markedRoot hu (cert k n l hi d)
  rw [Fintype.card_fin] at p
  exact p

#print axioms taggedBound
end Cohorts
end Seam.PhysicalSum.Bands
end

namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

namespace Cohorts
variable {g : H → Status} {r : H → Run}


def finalMass (g : H → Status) (u : ℕ) (b : Fin 11) (m : Mask) (r : H → Run) :=
  (∏ j,Wide.fee u b.val (g j) (r j)) * History2754.coeff b (Choice.plain ∘ r) m

theorem coeffNN (b : Fin 11) (m : Mask) (r : H → Run) :
    0 ≤ History2754.coeff b (Choice.plain ∘ r) m := by
  rw [← rankOnce]
  exact div_nonneg (sum_nonneg fun _ _ => nonnegAvg _) (by positivity)

theorem massNN (g : H → Status) (u : ℕ) (b : Fin 11) (m : Mask) (r : H → Run) :
    0 ≤ finalMass g u b m r :=
  mul_nonneg (prod_nonneg fun _ _ => Paired.costPos ..) (coeffNN ..)

theorem feeLe (g : Status) (u b : ℕ) (r : Run) (v : Bool) :
    Wide.fee u b g r ≤ Paired.cost g u b v (.plain r) := by
  unfold Wide.fee Paired.cost
  split
  · exact le_rfl
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (mul_nonneg (Status.ratePos ..)
    (Nat.cast_nonneg _)) (by norm_num))
  apply Nat.cast_le.mpr
  simp only [prepaid,if_true,Choice.radius]
  split_ifs <;> decide

theorem massLe (g : H → Status) (u : ℕ) (b : Fin 11) (m : Mask) (r : H → Run) :
    finalMass g u b m r ≤ transition g u b m r := by
  rw [finalMass,transition,←sends]
  exact mul_le_mul_of_nonneg_right
    (prod_le_prod (fun _ _ => Paired.costPos ..) (fun _ _ => feeLe ..)) (coeffNN ..)

theorem onRow (b : Fin 11) (h : Well b.val g) (m : Mask)
    (ok : finalMass g u b m r ≠ 0) : transition g u b m r ≠ 0 :=
  ne_of_gt (lt_of_lt_of_le (lt_of_le_of_ne (massNN ..) (Ne.symm ok)) (massLe ..))

theorem finalUpper (b : Fin 11) (h : Well b.val g) (m : Mask) (u : ℕ) (r : H → Run) :
    finalMass g u b m r ≤ charge g u b.val (entered g r) *
      (if allowed g b.val r then tariff g r 1 * History2754.coeff b (Choice.plain ∘ r) m else 0) := by
  split
  · have eq : (∏ j,Wide.fee u b.val (g j) (r j)) = paidSend g u b.val r 1 := by
      simp [paidSend]
    rw [finalMass,eq,splitPayment,mul_assoc]
    refine mul_le_mul_of_nonneg_right (topTicket h u r) (mul_nonneg ?_ (coeffNN ..))
    simp only [tariff,ite_self,mul_one]
    exact prod_nonneg fun _ _ => by unfold unitFee;split_ifs <;> positivity
  rename_i no
  rw [mul_zero]
  exact le_of_eq (Classical.byContradiction fun z => no (validRow b h m (onRow b h m z)))

#print axioms finalUpper
end Cohorts
end Seam.PhysicalSum.Bands
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
