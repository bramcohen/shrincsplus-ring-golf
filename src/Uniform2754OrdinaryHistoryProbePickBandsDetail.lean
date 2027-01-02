import Uniform2754OrdinaryHistoryProbePickBandsLine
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


open PhysicalRanks

def tested (b : Fin 11) (a : Fin (radix b.val)) (x : Masks.Mask) (r : Run) :=
  avg fun z => Masks.ind (Paths.offerAt b.val (r.atom 1) z ≤ testRank b.val a x)

def lineWeight (v : Status) (A D : Prop) (n : ℚ) (b : Fin 11)
    (a : Fin (radix b.val)) (x : Masks.Mask) (r : Run) :=
  Masks.ind (gate v A D r) *
    (unitFee v r * (if r.wide then n else 1)) * tested b a x r

def maskProduct (g : H → Status) (u : ℕ) (b : Fin 11) (m : Mask)
    (S : Finset H) (n : ℚ) (F : ℕ → ℚ) :=
  avg fun a => ∑ x : Masks.Mask,orientation m x *
    evaluateLine F (∏ j,line (g j) u b.val
      (lineWeight (g j) (j∈S) (j∈layer b.val 2 g) n b a x))

def cut (g : H → Status) (b : Fin 11) (S : Finset H) (r : H → Run) :=
  Masks.ind (∀ j,gate (g j) (j∈S) (j∈layer b.val 2 g) (r j))

theorem lineSum (g : H → Status) (u : ℕ) (b : Fin 11) (m : Mask)
    (S : Finset H) (n : ℚ) (F : ℕ → ℚ) :
    maskProduct g u b m S n F =
      ∑ r ∈ Wide.available u b.val g,
        cut g b S r * tariff g r n * History2754.coeff b (Choice.plain ∘ r) m *
          F (live (moved b.val g r)).card := by
  unfold maskProduct
  simp_rw [←evaluateProduct,mul_sum]
  conv_lhs =>
    arg 1
    ext a
    rw [sum_comm]
  have dist {A B : Type} [Fintype A] (s : Finset B) (f : A → B → ℚ) :
      avg (fun a => ∑ i ∈ s,f a i) = ∑ i ∈ s,avg (fun a => f a i) := by
    unfold avg
    rw [sum_comm,sum_div]
  rw [dist]
  refine sum_congr rfl fun r _ => ?_
  rw [History2754.coeff,←avgTimes,←avgRight]
  apply congrArg avg
  funext a
  rw [mul_sum,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  simp only [cut,Masks.allProduct,tariff,lineWeight,prod_mul_distrib,tested,
    Function.comp_apply,Choice.run]
  ring

theorem sliceEq (u : ℕ) (b : Fin 11) (m : Mask)
    (S : Finset H) (sub : S ⊆ eligible b.val g) (F : ℕ → ℚ) :
    slice g u b m S F = (maskProduct g u b m S 0 F + maskProduct g u b m S 2 F)/2 := by
  rw [lineSum,lineSum,←sum_add_distrib,sum_div,slice,sum_filter]
  refine sum_congr rfl fun r _ => ?_
  rw [cut,gateEq sub,whenPaid,unitTransition]
  by_cases e : entered g r = S
  · by_cases v : allowed g b.val r
    · simp only [Masks.ind,e,v,and_self,if_true]
      ring
    simp [Masks.ind,e,v]
  simp [Masks.ind,e]

end Cohorts
end Seam.PhysicalSum.Bands
namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

namespace Cohorts
variable {g : H → Status} {r : H → Run}


theorem testedDark (b : Fin 11) (a : Fin (radix b.val)) (x : Masks.Mask) :
    tested b a x .dark = 1 := by
  have : Nonempty (Fin (radix b.val)) := ⟨a⟩
  have ok (z : Fin (radix b.val)) :
      Paths.offerAt b.val (Run.dark.atom 1) z ≤ testRank b.val a x := by
    intro i
    have neq : 4 ≠ i.val := by omega
    simp [Paths.offerAt,Run.atom,Paths.select,neq]
  simp only [tested,Masks.ind,if_pos (ok _),avgConst]

def row (v : Status) (u : ℕ) (A D : Prop) (n : ℚ) (b : Fin 11)
    (a : Fin (radix b.val)) (x : Masks.Mask) :=
  line v u b.val (lineWeight v A D n b a x)

theorem idleLine (v : Status) (off : v.live=false) (u : ℕ) (D : Prop)
    (n : ℚ) (b : Fin 11) (a : Fin (radix b.val)) (x : Masks.Mask) :
    row v u False D n b a x = 1 := by
  have dark : Run.dark ∈ (Paired.menu v u b.val).toFinset := by
    simp [Paired.menu,off]
  unfold row line
  rw [sum_eq_single_of_mem .dark dark]
  · simp [lineWeight,gate,Masks.ind,testedDark,unitFee,Run.wide,still,off]
  intro r _ ne
  simp [lineWeight,gate,Masks.ind,ne,off]

theorem rowEq (v w : Status) (eq : v.live=w.live) (u : ℕ) (A D E : Prop)
    (same : A → (D ↔ E)) (n : ℚ) (b : Fin 11)
    (a : Fin (radix b.val)) (x : Masks.Mask) :
    row v u A D n b a x = row w u A E n b a x := by
  have t (r : Run) : gate v A D r ↔ gate w A E r := by
    unfold gate
    rw [eq]
    by_cases h : A
    · rw [same h]
    simp [h]
  simp only [row,line,Paired.menu,eq,lineWeight,t,unitFee,still]
  rfl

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


def powers (u : ℕ) (b : Fin 11) (n : ℚ) (a : Fin (radix b.val)) (x : Masks.Mask)
    (k total t : ℕ) :=
  row .centered u False False n b a x ^ k *
    row .pending u True False n b a x ^ (total-t) *
    row .pending u True True n b a x ^ t

theorem unitPowers (u : ℕ) (b : Fin 11) (n : ℚ) (a : Fin (radix b.val)) (x : Masks.Mask)
    (S : Finset H) (sub : S ⊆ eligible b.val g) :
    (∏ j,row (g j) u (j∈S) (j∈layer b.val 2 g) n b a x) =
      powers u b n a x (live g).card S.card (S ∩ layer b.val 2 g).card := by
  let T := S ∩ layer b.val 2 g
  have ts : T ⊆ S := inter_subset_left
  have off (j : H) (hj : j ∈ S) : j ∉ live g := by
    have frame {i : ℕ} (h : j ∈ layer b.val i g) : j ∉ live g := by
      unfold layer at h
      split at h
      · exact fun v => disjoint_left.mp (separate g _) v h
      exact (notMem_empty _ h).elim
    rcases mem_union.mp (sub hj) with z|p
    · exact frame z
    rcases mem_union.mp p with z|p
    · exact frame z
    intro v
    exact (mem_sdiff.mp p).2 (mem_union_left _ (mem_union_left _ (mem_union_left _ v)))
  have prod (U : Finset H) (z : Series8) :
      z^U.card = ∏ j,if j∈U then z else 1 := by
    rw [← prod_filter,show univ.filter (fun j => j ∈ U)=U by ext; simp,prod_const]
  change _ = powers u b n a x (live g).card S.card T.card
  unfold powers
  rw [←card_sdiff_of_subset ts,prod (live g),prod (S \ T),prod T,←prod_mul_distrib,←prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  by_cases c : j ∈ live g
  · have no : j ∉ S := fun p => off j p c
    have on : (g j).live = Status.centered.live := (mem_filter.mp c).2
    simp only [if_pos c,if_neg (fun p : j ∈ S \ T => no (mem_sdiff.mp p).1),
      if_neg (fun p : j ∈ T => no (ts p)),mul_one]
    rw [show (j∈S) = False from eq_false no]
    exact rowEq _ .centered on u False _ False (fun f => f.elim) .. 
  have inactive : (g j).live=false := Bool.eq_false_iff.mpr
    (fun y => c (mem_filter.mpr ⟨mem_univ _,y⟩))
  rw [if_neg c,one_mul]
  by_cases member : j ∈ S
  · by_cases recent : j ∈ layer b.val 2 g
    · have t : j ∈ T := mem_inter.mpr ⟨member,recent⟩
      rw [if_pos t,if_neg (fun p : j ∈ S \ T => (mem_sdiff.mp p).2 t),one_mul,
        show (j∈S)=True from eq_true member,show (j ∈ layer b.val 2 g)=True from eq_true recent]
      exact rowEq _ .pending inactive u _ _ _ (fun _ => Iff.rfl) ..
    have nt : j ∉ T := fun h => recent (mem_inter.mp h).2
    rw [if_neg nt,if_pos (mem_sdiff.mpr ⟨member,nt⟩),mul_one,
      show (j∈S)=True from eq_true member,show (j ∈ layer b.val 2 g)=False from eq_false recent]
    exact rowEq _ .pending inactive u _ _ _ (fun _ => Iff.rfl) ..
  rw [if_neg (fun p : j ∈ T => member (ts p)),
    if_neg (fun p : j ∈ S \ T => member (mem_sdiff.mp p).1),one_mul,
    show (j∈S)=False from eq_false member,idleLine _ inactive]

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


def evalPowers (u : ℕ) (b : Fin 11) (m : Mask) (n : ℚ)
    (k total t : ℕ) (F : ℕ → ℚ) :=
  avg fun a => ∑ x : Masks.Mask,orientation m x *
    evaluateLine F (powers u b n a x k total t)

def mixed (u : ℕ) (b : Fin 11) (m : Mask)
    (k total t : ℕ) (F : ℕ → ℚ) :=
  (evalPowers u b m 0 k total t F + evalPowers u b m 2 k total t F)/2

theorem powersEval (u : ℕ) (b : Fin 11) (m : Mask)
    (S : Finset H) (sub : S ⊆ eligible b.val g) (n : ℚ) (F : ℕ → ℚ) :
    maskProduct g u b m S n F =
      evalPowers u b m n (live g).card S.card (S ∩ layer b.val 2 g).card F := by
  unfold maskProduct evalPowers
  apply congrArg avg
  funext a
  exact sum_congr rfl fun x _ => congrArg (fun p => orientation m x * evaluateLine F p)
    (unitPowers u b n a x S sub)

theorem sliceValue (u : ℕ) (b : Fin 11) (m : Mask)
    (S : Finset H) (sub : S ⊆ eligible b.val g) (F : ℕ → ℚ) :
    slice g u b m S F =
      mixed u b m (live g).card S.card (S ∩ layer b.val 2 g).card F := by
  rw [sliceEq u b m S sub,powersEval u b m S sub,powersEval u b m S sub,mixed]

def counted (u : ℕ) (b : Fin 11) (m : Mask) (k live two three remaining : ℕ)
    (V : ℕ → ℕ → ℕ → ℚ) :=
  estimate two three remaining (max 1 (4096*startRate u b.val)) (fun n t =>
    if n < k then max 0 (mixed u b m live n t (fun j => V j n t)) else 0)

theorem countedBound (hu : Width u) (b : Fin 11) (h : Well b.val g) (m : Mask) (k : ℕ)
    (V : ℕ → ℕ → ℕ → ℚ) (pos : ∀ j n t,0 ≤ V j n t) :
    roll g u k b m V ≤ counted u b m k (live g).card (layer b.val 2 g).card
      (layer b.val 3 g).card (old g b.val).card V := by
  unfold counted
  refine compressed hu b h m k V pos
    (fun n t => max 0 (mixed u b m (live g).card n t (fun j => V j n t)))
    (fun _ _ => le_max_left ..) ?_
  intro S sub _
  rw [sliceValue u b m S sub]
  exact le_max_right ..

end Cohorts
end Seam.PhysicalSum.Bands
namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

namespace Cohorts
variable {g : H → Status} {r : H → Run}


def Counts.size (s : Counts) := s.lit+s.one+s.two+s.three

theorem layerSeparate (g : H → Status) (b i : ℕ) :
    Disjoint (live g) (layer b i g) := by
  unfold layer
  split
  · exact separate ..
  simp

theorem layerDiff (g : H → Status) (b i j : ℕ) (ne : i ≠ j) :
    Disjoint (layer b i g) (layer b j g) := by
  unfold layer
  split_ifs <;> try simp
  refine disjoint_left.mpr fun a h k => ?_
  obtain ⟨s,l,m,e⟩ := (mem_filter.mp h).2
  obtain ⟨t,r,n,p⟩ := (mem_filter.mp k).2
  have := (Status.released.inj (e.symm.trans p)).1
  omega

theorem countTotal (g : H → Status) (b : ℕ) :
    (state b g).size + (old g b).card = Fintype.card H := by
  let S := live g ∪ layer b 1 g ∪ layer b 2 g ∪ layer b 3 g
  have two : Disjoint (live g ∪ layer b 1 g) (layer b 2 g) :=
    disjoint_union_left.mpr ⟨layerSeparate ..,layerDiff _ _ _ _ (by decide)⟩
  have three : Disjoint (live g ∪ layer b 1 g ∪ layer b 2 g) (layer b 3 g) :=
    disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨layerSeparate ..,
      layerDiff _ _ _ _ (by decide)⟩,layerDiff _ _ _ _ (by decide)⟩
  have eq : (state b g).size = S.card := by
    unfold S
    rw [card_union_of_disjoint three,card_union_of_disjoint two,
      card_union_of_disjoint (layerSeparate ..)]
    rfl
  rw [eq,old,card_sdiff_of_subset (subset_univ _),card_univ]
  exact Nat.add_sub_of_le (card_le_univ S)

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


def movePrice (u k n : ℕ) (b : Fin 11) (a : ℕ) (s : Counts) (next : ℕ → Counts → ℚ) :=
  counted u b ∅ k s.lit s.two s.three (n-s.size)
    (fun j m t => next (max a m) (s.advance j m t))

def total (u k n : ℕ) (E : ℕ → Counts → ℚ) : ℕ → ℕ → Counts → ℚ
  | 0 => fun a s => max 0 (E a s)
  | p+1 => fun a s => max 0 (movePrice u k n ⟨7-(p+1),by omega⟩ a s (total u k n E p))

def initial (u k n : ℕ) (E : ℕ → Counts → ℚ) (i : ℕ) :=
  if i=0 then 0 else total u k n E 7 0 ⟨i,0,0,0⟩

theorem totalNN (u k n : ℕ) (E : ℕ → Counts → ℚ) (p a : ℕ) (s : Counts) :
    0 ≤ total u k n E p a s := by
  cases p <;> rw [total] <;> exact le_max_left ..

theorem rolled (hu : Width u) (b : Fin 11) (h : Well b.val g) (k a : ℕ)
    (next : ℕ → Counts → ℚ) (nn : ∀ i s,0 ≤ next i s) :
    roll g u k b ∅ (fun j m t => next (max a m) ((state b.val g).advance j m t)) ≤
      movePrice u k (Fintype.card H) b a (state b.val g) next := by
  have eq : Fintype.card H - (state b.val g).size = (old g b.val).card := by
    have := countTotal g b.val
    omega
  rw [movePrice,eq]
  exact countedBound hu b h ∅ k _ (fun _ _ _ => nn ..)

def Terminal (u k : ℕ) (d : Fin 4) (C : RowCost H) (j : Band) (E : ℕ → Counts → ℚ) :=
  ∀ a g, Well 7 g → directRun u k d C j 0 a g ≤ E a (state 7 g)

theorem initialClaim (hu : Width u) {d : Fin 4} {C : RowCost H} {j : Band}
    {E : ℕ → Counts → ℚ} (cert : Terminal u k d C j E) :
    RootClaim u k d C j (initial u k (Fintype.card H) E) := by
  let n := Fintype.card H
  let value : Weight := fun b => total u k n E (7-b)
  refine rootClaim ⟨value,?_,?_,?_,?_⟩
  · simp [initial]
  · intro i hi _
    rw [initial,if_neg (by omega : i ≠ 0)]
  · intro a g h
    exact (cert a g h).trans (le_max_right ..)
  intro b hb a g h
  have step := rolled hu b h k a (total u k n E (7-(b.val+1)))
    (totalNN u k n E _)
  apply step.trans
  change movePrice u k n b a (state b.val g) (total u k n E (7-(b.val+1))) ≤
    total u k n E (7-b.val) a (state b.val g)
  conv_rhs => rw [show 7-b.val = 7-(b.val+1)+1 by omega,total]
  have eq : (⟨7-(7-(b.val+1)+1),by omega⟩ : Fin 11)=b := Fin.ext (by dsimp;omega)
  rw [eq]
  exact le_max_right ..


abbrev Deck := Fin 3 → ℕ → Fin 4 → ℕ → Counts → ℚ

def deckRate (E : Deck) : Rates := fun k i =>
  if i.val+1 ≤ 2 then 0 else ∑ d : Fin 4, Load.unitCap k *
    rootMix (Event.width k) (i.val+1) (initial (Event.width k) 26 (i.val+1) (E k (i.val+1) d))

theorem terminalBound (C : Costs) {j : Band} (direct : j.val < 3) (E : Deck)
    (cert : ∀ k n, 3 ≤ n → n ≤ 28 → ∀ d,
      Terminal (Event.width k) 26 d (C k n d) j (E k n d)) :
    tableCost (bill C 26 j) ≤ tableCost (deckRate E) := by
  refine directRateBound direct (fun k n d => initial (Event.width k) 26 n (E k n d)) ?_
  intro k n l hi d
  have hu : Width (Event.width k) := by fin_cases k <;> unfold Width <;> decide
  have p := initialClaim hu (cert k n l hi d)
  rw [Fintype.card_fin] at p
  exact p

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


def marked (w : ℕ) (g : H → Status) := univ.filter (tagged g w 2)

theorem present (h : Well b g) (a : ℕ) : (marked a g).card ≤ 1 :=
  card_le_one.mpr fun _ hx _ hy =>
    h.marks _ _ (Or.inl rfl) _ _ (mem_filter.mp hx).2 (mem_filter.mp hy).2

theorem submarked (g : H → Status) (w : ℕ) : marked w g ⊆ released w g := by
  intro j hj
  obtain ⟨t,e⟩ := (mem_filter.mp hj).2
  exact mem_filter.mpr ⟨mem_univ _,t,2,true,e⟩

theorem markStays (g : H → Status) (r : H → Run) {w : ℕ} (early : w < b) :
    marked w (moved b g r) = marked w g \ entered g r := by
  ext j
  rw [mem_sdiff]
  constructor
  · intro h
    have old := oldMark (b:=b) early.ne ((mem_filter.mp h).2)
    have z := submarked _ _ h
    rw [retained _ early] at z
    exact ⟨mem_filter.mpr ⟨mem_univ _,old⟩,(mem_sdiff.mp z).2⟩
  rintro ⟨hj,no⟩
  obtain ⟨t,e⟩ := (mem_filter.mp hj).2
  have off : r j = .dark := Classical.byContradiction fun h =>
    no (mem_filter.mpr ⟨mem_univ _,by rw [e];rfl,h⟩)
  exact mem_filter.mpr ⟨mem_univ _,t,(movedOff j off).trans e⟩

theorem markNew (h : Well b g) (r : H → Run) (j : H) :
    j ∈ marked b (moved b g r) ↔ Paired.two (Choice.plain ∘ r) j := by
  constructor
  · intro p
    have a := (newMark h.ready (mem_filter.mp p).2).2
    exact a.resolve_left fun x => Paired.plainSmall _ x.1
  intro p
  have tag := Paired.isTwo _ _ p
  have charge : defer (Choice.plain ∘ r) j = true := decide_eq_true (Or.inr p)
  have eq : ∃ i,r j = .send i := by
    simp only [Function.comp_apply,Choice.radius] at tag
    cases hr : r j <;> simp [hr,Run.wide] at tag ⊢
  obtain ⟨i,e⟩ := eq
  refine mem_filter.mpr ⟨mem_univ _,((Choice.plain ∘ r) j).shape.finalBit-1,?_⟩
  unfold moved afterwards Status.after
  rw [tag,charge]
  by_cases ix : 3 = i <;> simp [Function.comp_apply,e,Choice.shape,Run.atSlot,Event.live,ix]

theorem markCount (h : Well b g) (r : H → Run) :
    (marked b (moved b g r)).card = if Paired.has (Choice.plain ∘ r) 2 then 1 else 0 := by
  split
  · rename_i e
    have eq : marked b (moved b g r) = {e.choose} := by
      ext j
      rw [markNew h,mem_singleton]
      exact ⟨fun p => uniqueTwo _ _ _ p ⟨e,rfl⟩,fun p => ⟨e,p.symm⟩⟩
    rw [eq,card_singleton]
  rename_i e
  apply card_eq_zero.mpr
  exact eq_empty_of_forall_notMem fun j hj => e ⟨j,isTwo _ j ((markNew h r j).mp hj)⟩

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


def marks (b a : ℕ) (g : H → Status) :=
  if a ≤ b then marked (b-a) g else ∅

theorem within (b a : ℕ) (g : H → Status) : marks b a g ⊆ layer b a g := by
  unfold marks layer
  split
  · exact submarked ..
  exact Subset.rfl

theorem boundMarks (h : Well b g) (a : ℕ) : (marks b a g).card ≤ 1 := by
  unfold marks
  split
  · exact present h _
  simp

structure Marked where
  base : Counts
  one : ℕ
  two : ℕ
  three : ℕ
  deriving DecidableEq

def detail (b : ℕ) (g : H → Status) : Marked :=
  ⟨state b g,(marks b 1 g).card,(marks b 2 g).card,(marks b 3 g).card⟩

def Marked.step (s : Marked) (j n t hits tag : ℕ) : Marked :=
  ⟨s.base.advance j n t,tag,s.one,s.two-hits⟩

def sent (r : H → Run) : ℕ := if Paired.has (Choice.plain ∘ r) 2 then 1 else 0

def hits (b : ℕ) (g : H → Status) (r : H → Run) := (entered g r ∩ marks b 2 g).card

theorem nextMarks (h : Well b g) (mem : r ∈ Wide.available u b g)
    (ix : Fin 11) (e : ix.val=b) (m : Mask) (ok : transition g u ix m r ≠ 0) :
    detail (b+1) (moved b g r) =
      (detail b g).step (live (moved b g r)).card (activations g r) (late b g r)
        (hits b g r) (sent r) := by
  have first : (marks (b+1) 1 (moved b g r)).card = sent r := by
    rw [marks,if_pos (by omega : 1 ≤ b+1),Nat.add_sub_cancel]
    exact markCount h r
  have second : marks (b+1) 2 (moved b g r) = marks b 1 g := by
    by_cases a : 1 ≤ b
    · rw [marks,marks,if_pos (by omega),if_pos a,show b+1-2=b-1 by omega,
        markStays g r (by omega)]
      have eq := lastRetained h ix e m ok (b-1) (by omega)
      rw [retained _ (by omega)] at eq
      refine sdiff_eq_self_of_disjoint (disjoint_left.mpr fun j hj z => ?_)
      have sub := submarked _ _ hj
      exact (mem_sdiff.mp (show j ∈ released (b-1) g \ entered g r by rw [eq];exact sub)).2 z
    rw [marks,marks,if_neg (by omega),if_neg a]
  have third : marks (b+1) 3 (moved b g r) = marks b 2 g \ entered g r := by
    by_cases a : 2 ≤ b
    · rw [marks,marks,if_pos (by omega),if_pos a,show b+1-3=b-2 by omega]
      exact markStays _ _ (by omega)
    rw [marks,marks,if_neg (by omega),if_neg a,empty_sdiff]
  simp only [detail,Marked.step,hits,first,second,third,card_sdiff,updated h mem ix e m ok]

end Cohorts
end Seam.PhysicalSum.Bands
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
