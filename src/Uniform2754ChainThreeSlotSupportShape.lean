import Uniform2754ChainThreeSlotSupport

/-!
Statement and proofs; built by the lead before landing.

New module (no old counterpart). Three-grid brief **WordSupply**, slot part, tightened after the
referee audit of `Uniform2754ChainThreeSlotSupport`. The slot support now matches the script's
`chosen`/`route`/`packet` (`docs/reduction/scripts/three_grid_stopping.py`) on three points.

* Strict records (`recWS`, `rowWS`, `rowMemS`): a direct record is listed only if it is allowed
  (`Record.allowed`, kept by `Hybrid.strict` in `Leg.valid`): not when `feasible q s d 1 g` and
  `stop p 1 r g = some 0`. This is `chosen`'s test `rule(1,g,H-n)[1] != 0`.
* Shape fields (`marksEq`, `earlyEq`, `returnsEq`): on an available bin the slot sizes determine
  three shape fields. The stamped labels are exactly the tagged dark labels, each with one visit
  (`stampSafe`, `stamped_eq`), and the marked set lies inside them. So
  `marks = draws true + draws false`, `early = draws true`, and `returns = evenSum` (the marked
  half of each split stamp).
* Labels left (`budget`): participants and stamped labels are disjoint in `Fin n`, so
  `σ.1 + σ.2.1 + marks ≤ n`. Every group adds at least zero labels, so this total bound is
  equivalent to the script's per-step `left = H − c`.

`slotPolyS g q f d M n p σ m` has support the strict row words of `σ.1+σ.2.1` participants whose
sizes pass `shapeOk n σ`, and the coefficient of `slotPoly`. `slotHypS` is `hl` of
`polynomial_bound`, and `wordBoundS` is `wordBound` with this slot polynomial.

For PriceRows: Lean's `stop p j r g` reads route's remaining `r`, which starts at the schema's `g`
on every record. The script's `rule` reads `left = H − c`. A Lean menu reproduces `rule` when
`M d c` uses `left = r − c` in its stop function. That is a property of the u=1/2 menu PriceRows
defines, not of this support.

No hypotheses beyond membership in `strips`.
-/

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open Reentry.Partial.Flex.Wide.Repair.Hybrid
open scoped Classical
noncomputable section
set_option Elab.async false

namespace Coins.Account.CarrierFinite.SlotSupportShape
open Colors Rolling CarrierSupply CarrierAccept PhysicalRanks SlotSupport
variable {H : Type} [DecidableEq H]

section Rec
variable {q s : ℕ} {d : Fin 4} {p : Policy}

/-! ### Strict record and row words -/

def recWS (q s : ℕ) (d : Fin 4) (p : Policy) (r g : ℕ) : Finset RecWord :=
  (if 0 < g ∧ ¬(Hybrid.feasible q s d 1 g ∧ Hybrid.stop p 1 r g = some 0) then
      (pair (stampVisit s d 0) 1).image fun sz => (none,sz,1) else ∅) ∪
  (routeW q s d p (2*Wide.Repair.cut s d+2) 1 r g).biUnion fun t =>
    (bagW s d t.2.1 t.2.2.2.1 t.2.2.1).image fun u =>
      (some (t.1,t.2.1,t.2.2.1,t.2.2.2.1,u.1),t.2.2.2.2.1 ++ u.2.1,t.2.2.2.2.2+u.2.2)

theorem recMemS (M : Finset H) {r g : ℕ} {A : Finset H} {x : Record H}
    (h : x.fits p r q s d A g) (al : x.allowed p r q s d g) :
    (sketch x,stType (splitMarks M (x.stamps s r d)),(x.output A).card-A.card) ∈
      recWS q s d p r g := by
  obtain ⟨m,_⟩ := recMem M h
  cases x with
  | direct i =>
    obtain ⟨pos,out⟩ := h
    have c : (insert i A).card = A.card+1 := card_insert_of_notMem out
    refine mem_union_left _ ?_
    rw [if_pos ⟨pos,al⟩]
    refine mem_image.mpr ⟨_,pairMem (stampVisit s d 0) M {i},?_⟩
    simp only [sketch,Record.stamps,Record.output,c,splitMarks,stType,
      List.map_cons,List.map_nil,Prod.mk.injEq,true_and]
    omega
  | ordered ys b v l D xs =>
    rcases mem_union.mp m with h1 | h2
    · exfalso
      split at h1
      · obtain ⟨_,_,e⟩ := mem_image.mp h1
        simp [sketch] at e
      · simp at h1
    · exact mem_union_right _ h2

def rowWS (p : Menu) (r q z s : ℕ) : List (Fin 4) → ℕ → Finset (List Sketch × Sizes)
  | [],_ => {([],[])}
  | d::ds,c => (recWS q s d (p d c) r (Wide.Repair.quota s q z d c)).biUnion fun x =>
      (rowWS p r q z s ds (c+x.2.2)).image fun t => (x.1 :: t.1,x.2.1 ++ t.2)

theorem rowMemS (M : Finset H) {P : Menu} {r z : ℕ} {ds : List (Fin 4)} :
    ∀ {A : Finset H} {xs : List (Record H)}, Hybrid.schema P r q z s ds A xs →
      strict P r q z s ds A xs →
      (xs.map sketch,stType (splitMarks M (stamps s r ds xs))) ∈ rowWS P r q z s ds A.card := by
  induction ds with
  | nil =>
    intro A xs e _
    cases xs with
    | nil => simp [rowWS,Hybrid.stamps,splitMarks,stType]
    | cons => simp [Hybrid.schema] at e
  | cons d ds ih =>
    intro A xs e st
    cases xs with
    | nil => simp [Hybrid.schema] at e
    | cons x xs =>
      obtain ⟨fit,tail⟩ := e
      obtain ⟨al,stail⟩ := st
      have xm := recMemS M fit al
      have le := (recMem M fit).2
      have t := ih tail stail
      refine mem_biUnion.mpr ⟨_,xm,mem_image.mpr
        ⟨(xs.map sketch,stType (splitMarks M (Hybrid.stamps s r ds xs))),?_,?_⟩⟩
      · simpa only [show A.card+((x.output A).card-A.card) = (x.output A).card by omega] using t
      · simp only [List.map_cons,Hybrid.stamps,splitAppend,typeAppend]

end Rec

/-! ### Size sums -/

/-- The marked half of the split sizes: entries `0, 2, 4, …`. -/
def evenSum : Sizes → ℕ
  | [] => 0
  | [a] => a.2
  | a::_::t => a.2 + evenSum t

def nowCard (X : Stamps H) : ℕ := (X.map fun x => if x.1.now then x.2.card else 0).sum
def allCard (X : Stamps H) : ℕ := (X.map fun x => x.2.card).sum
def markCard (M : Finset H) (X : Stamps H) : ℕ := (X.map fun x => (x.2 ∩ M).card).sum

theorem drawsTrue (M : Finset H) (X : Stamps H) :
    Colors.draws true (stType (splitMarks M X)) = nowCard X := by
  induction X with
  | nil => rfl
  | cons x X ih =>
    obtain ⟨v,U⟩ := x
    have e := card_inter_add_card_sdiff U M
    simp only [splitMarks,stType,List.map_cons,Colors.draws,nowCard,List.sum_cons] at ih ⊢
    rw [ih]
    by_cases h : v.now <;> simp [h] <;> omega

theorem drawsBoth (M : Finset H) (X : Stamps H) :
    Colors.draws true (stType (splitMarks M X)) + Colors.draws false (stType (splitMarks M X)) =
      allCard X := by
  induction X with
  | nil => rfl
  | cons x X ih =>
    obtain ⟨v,U⟩ := x
    have e := card_inter_add_card_sdiff U M
    simp only [splitMarks,stType,List.map_cons,Colors.draws,allCard,List.sum_cons] at ih ⊢
    by_cases h : v.now <;> simp [h] <;> omega

theorem evenEq (M : Finset H) (X : Stamps H) :
    evenSum (stType (splitMarks M X)) = markCard M X := by
  induction X with
  | nil => rfl
  | cons x X ih =>
    obtain ⟨v,U⟩ := x
    simp only [splitMarks,stType,List.map_cons,evenSum,markCard,List.sum_cons] at ih ⊢
    rw [ih]

variable {n : ℕ}

theorem sumStamped (X : Stamps (Fin n)) : ∑ i, (Hybrid.stamped i X).length = allCard X := by
  induction X with
  | nil => simp [Hybrid.stamped,allCard]
  | cons x X ih =>
    obtain ⟨v,U⟩ := x
    simp only [Hybrid.stamped,List.length_append,sum_add_distrib,allCard,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    congr 1
    rw [show (∑ i : Fin n, (if i ∈ U then [v] else []).length) = ∑ i : Fin n, if i ∈ U then 1 else 0 from
      sum_congr rfl fun i _ => by split <;> rfl, sum_boole]
    simp

theorem sumNow (X : Stamps (Fin n)) :
    ∑ i, ((Hybrid.stamped i X).filter fun v => v.now).length = nowCard X := by
  induction X with
  | nil => simp [Hybrid.stamped,nowCard]
  | cons x X ih =>
    obtain ⟨v,U⟩ := x
    simp only [Hybrid.stamped,List.filter_append,List.length_append,sum_add_distrib,nowCard,
      List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    congr 1
    by_cases h : v.now
    · rw [if_pos h,show (∑ i : Fin n, ((if i ∈ U then [v] else []).filter fun v => v.now).length) =
          ∑ i : Fin n, if i ∈ U then 1 else 0 from sum_congr rfl fun i _ => by
            split <;> simp [h], sum_boole]
      simp
    · rw [if_neg h]
      exact sum_eq_zero fun i _ => by split <;> simp [h]

theorem sumMarked (M : Finset (Fin n)) (X : Stamps (Fin n)) :
    ∑ i ∈ M, (Hybrid.stamped i X).length = markCard M X := by
  induction X with
  | nil => simp [Hybrid.stamped,markCard]
  | cons x X ih =>
    obtain ⟨v,U⟩ := x
    simp only [Hybrid.stamped,List.length_append,sum_add_distrib,markCard,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    congr 1
    rw [show (∑ i ∈ M, (if i ∈ U then [v] else []).length) = ∑ i ∈ M, if i ∈ U then 1 else 0 from
      sum_congr rfl fun i _ => by split <;> rfl, sum_boole, inter_comm]
    simp [filter_mem_eq_inter]

/-! ### Shape fields of an available bin -/

variable {g q f d : ℕ} {M : Policies} {z : Lanes n}

/-- Per label: one visit at most, none on participants. -/
theorem labelFacts {u : Leg n} (val : u.valid g q f d M) (i : Fin n) :
    takeBit ((u.kinds g d i).tags = true) = (Hybrid.stamped i (stamps d g u.mask u.row)).length ∧
    takeBit (u.kinds g d i = .early) =
      ((Hybrid.stamped i (stamps d g u.mask u.row)).filter fun v => v.now).length ∧
    Hybrid.cell i (participants u.run) + (Hybrid.stamped i (stamps d g u.mask u.row)).length ≤ 1 := by
  obtain ⟨_,_,sch,_⟩ := val
  have safe := stampSafe sch i
  refine ⟨?_,?_,safe⟩
  all_goals
    have vis : u.visits g d i = Hybrid.stamped i (stamps d g u.mask u.row) := (stamped_eq _ _ _).symm
    unfold Leg.kinds
    rw [vis]
    generalize hl : Hybrid.stamped i (stamps d g u.mask u.row) = l at safe
    by_cases dk : u.run i = .dark
    · rw [dk]
      match l, safe with
      | [], _ => simp [view,takeBit,Operation.tags]
      | [v], _ => by_cases h : v.now <;> simp [view,takeBit,Operation.tags,h]
      | _::_::_, safe => simp at safe; omega
    · have c : Hybrid.cell i (participants u.run) = 1 := by simp [Hybrid.cell,participants,dk]
      rw [c] at safe
      have l0 : l = [] := List.length_eq_zero_iff.mp (by omega)
      subst l0
      simp only [view,if_neg dk]
      split <;> split <;> simp [takeBit,Operation.tags]

theorem marksEq {u : Leg n} (val : u.valid g q f d M) :
    (summarize (u.kinds g d) (fun _ => Lane.none) 0 0).marks = allCard (stamps d g u.mask u.row) := by
  show ∑ i, takeBit ((u.kinds g d i).tags = true) = _
  rw [←sumStamped]
  exact sum_congr rfl fun i _ => (labelFacts val i).1

theorem earlyEq {u : Leg n} (val : u.valid g q f d M) :
    (summarize (u.kinds g d) (fun _ => Lane.none) 0 0).early = nowCard (stamps d g u.mask u.row) := by
  show ∑ i, takeBit (u.kinds g d i = .early) = _
  rw [←sumNow]
  exact sum_congr rfl fun i _ => (labelFacts val i).2.1

theorem returnsEq {u : Leg n} (val : u.valid g q f d M) :
    (markers (u.kinds g d) u.next).card = markCard (markers (u.kinds g d) u.next) (stamps d g u.mask u.row) := by
  rw [←sumMarked,card_eq_sum_ones]
  refine sum_congr rfl fun i hi => ?_
  have t := (mem_filter.mp hi).2
  have e := (labelFacts val i).1
  rw [t] at e
  simp only [takeBit,if_true] at e
  exact e

theorem budget {u : Leg n} (val : u.valid g q f d M) :
    (participants u.run).card + allCard (stamps d g u.mask u.row) ≤ n := by
  rw [←sumStamped]
  have h : ∑ i : Fin n, (Hybrid.cell i (participants u.run) +
      (Hybrid.stamped i (stamps d g u.mask u.row)).length) ≤ ∑ _i : Fin n, 1 :=
    sum_le_sum fun i _ => (labelFacts val i).2.2
  rw [sum_add_distrib] at h
  have c : ∑ i : Fin n, Hybrid.cell i (participants u.run) = (participants u.run).card := by
    simp only [Hybrid.cell]
    rw [sum_boole]
    simp
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at h
  omega

/-! ### The tightened slot polynomial -/

variable {p : Census} {σ : CarrierAccept.Shape}

/-- The size test of a shape: marks, early and returns, and the label budget. -/
def shapeOk (n : ℕ) (σ : CarrierAccept.Shape) (w : SlotWord) : Prop :=
  Colors.draws true w.2 + Colors.draws false w.2 = σ.2.2.2.1 ∧ Colors.draws true w.2 = σ.2.2.2.2.1 ∧
    evenSum w.2 = σ.2.2.2.2.2 ∧ σ.1 + σ.2.1 + σ.2.2.2.1 ≤ n

theorem slotMemS {t : Colors.Strip} (ht : t ∈ strips g q f d M z p σ) :
    slots (slotKey t) ∈ (rowWS (M d (p.b+p.c+p.d)) g q f d t.mask (σ.1+σ.2.1)).filter
      (shapeOk n σ) := by
  have cl := centersLen ht
  have fl := freshLen ht
  obtain ⟨b,⟨hb,hp,hs⟩,rfl⟩ := mem_strips.mp ht
  have x : (chart g d b).real g q f d M z := ⟨b,hb,rfl⟩
  have pc : (participants b.Y.run).card = σ.1+σ.2.1 := by
    change (participants (chart g d b).run).card = _
    rw [participants_eq x,card_union_of_disjoint centersFresh,← cl,← fl]
    change _ = (ribbon _ _).length + (ribbon _ _).length
    rw [ribbonLen,ribbonLen]
  obtain ⟨u,_,val,rfl⟩ := hb
  subst hp
  have v2 := val
  obtain ⟨_,st,sch,_⟩ := v2
  rw [← pc]
  refine mem_filter.mpr ⟨rowMemS _ sch st,?_⟩
  subst hs
  have me := marksEq val
  have ee := earlyEq val
  have re := returnsEq val
  have bu := budget val
  change Colors.draws true (stType (splitMarks (markers (u.kinds g d) u.next) (stamps d g u.mask u.row))) +
      Colors.draws false (stType (splitMarks (markers (u.kinds g d) u.next) (stamps d g u.mask u.row))) = _ ∧
    Colors.draws true (stType (splitMarks (markers (u.kinds g d) u.next) (stamps d g u.mask u.row))) = _ ∧
    evenSum (stType (splitMarks (markers (u.kinds g d) u.next) (stamps d g u.mask u.row))) = _ ∧ _
  rw [drawsBoth,drawsTrue,evenEq]
  refine ⟨?_,?_,?_,?_⟩
  · exact me.symm
  · exact ee.symm
  · exact re.symm
  · have m2 : (shapeOf (binBlock g d (groupOf g d u))).2.2.2.1 = allCard (stamps d g u.mask u.row) := me
    rw [← pc, m2]
    exact bu

/-- The tightened slot polynomial. -/
def slotPolyS (g q f d : ℕ) (M : Policies) (n : ℕ) (p : Census) (σ : CarrierAccept.Shape) (m : Mask) :
    Polynomial SlotWord where
  support := (rowWS (M d (p.b+p.c+p.d)) g q f d m (σ.1+σ.2.1)).filter (shapeOk n σ)
  coeff w := max 0 (slotValue d g m w.1 w.2 / (perm w.2 : ℚ))
  nn _ _ := le_max_left _ _

theorem slotHypS : ∀ (z : Lanes n) p σ t, t ∈ strips g q f d M z p σ →
    slots (slotKey t) ∈ (slotPolyS g q f d M n p σ t.mask).support ∧
      slotFee (slotKey t) ≤ (slotPolyS g q f d M n p σ t.mask).coeff (slots (slotKey t)) := by
  intro z p σ t ht
  refine ⟨slotMemS ht,?_⟩
  change _ ≤ max 0 _
  rw [slotFee_closed ht]
  exact le_max_right _ _

/-- `BinBound` from any rank polynomial, with the tightened slot polynomial. -/
theorem wordBoundS (R : CarrierAccept.Shape → Mask → Polynomial RankWord)
    (hr : ∀ (z : Lanes n) p σ t, t ∈ strips g q f d M z p σ →
      runs (rankKey t) ∈ (R σ t.mask).support ∧
      rankFee σ (rankKey t) ≤ (R σ t.mask).coeff (runs (rankKey t))) :
    BinBound (n:=n) g q f d M
      (fun p σ => ∑ m ∈ masks, (R σ m).value * (slotPolyS g q f d M n p σ m).value) :=
  polynomial_bound n g q f d M R (fun p σ m => slotPolyS g q f d M n p σ m) hr slotHypS

end Coins.Account.CarrierFinite.SlotSupportShape
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
#print axioms Coins.Account.CarrierFinite.SlotSupportShape.recMemS
#print axioms Coins.Account.CarrierFinite.SlotSupportShape.rowMemS
#print axioms Coins.Account.CarrierFinite.SlotSupportShape.drawsTrue
#print axioms Coins.Account.CarrierFinite.SlotSupportShape.drawsBoth
#print axioms Coins.Account.CarrierFinite.SlotSupportShape.evenEq
#print axioms Coins.Account.CarrierFinite.SlotSupportShape.labelFacts
#print axioms Coins.Account.CarrierFinite.SlotSupportShape.marksEq
#print axioms Coins.Account.CarrierFinite.SlotSupportShape.earlyEq
#print axioms Coins.Account.CarrierFinite.SlotSupportShape.returnsEq
#print axioms Coins.Account.CarrierFinite.SlotSupportShape.budget
#print axioms Coins.Account.CarrierFinite.SlotSupportShape.slotMemS
#print axioms Coins.Account.CarrierFinite.SlotSupportShape.slotHypS
#print axioms Coins.Account.CarrierFinite.SlotSupportShape.wordBoundS
