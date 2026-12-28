import Uniform2754ChainThreeSlotValue

/-!
Statement and proofs; built by the lead before landing.

New module (no old counterpart). Three-grid brief **WordSupply**, slot part: the support
(`docs/reduction/ThreeGridLeanPlan.md`: "Bound the mass in each shape by the rank, marker and
routing sum at policy parameter 1/2"). With `Uniform2754ChainThreeSlotValue` it supplies the slot
hypothesis `hl` of `CarrierWordBound.polynomial_bound`.

The support is an explicit recursive set of slot words, the Lean form at word level of `route`,
`packet` and `group` in `docs/reduction/scripts/three_grid_stopping.py` (and `slot`/`marks` in
`three_grid_exact.py`). A word records each record's sketch and, for each stamp, the marked and
unmarked counts that `splitMarks` produces.
* `pair v m`: the split sizes of one stamp of `m` labels (marked `x`, unmarked `m-x`).
* `routeW`: words of `Hybrid.route`. At each band, if the stop value is `some l` the route ends;
  if `none`, a group of `m ≤ r` labels with `m = 0 ∨ (m-1)·capacity < g` is taken. `routeMem`:
  every `route` gives its word, with the number of labels added. `routeLen`: a route has at most
  `2(cut-j)+1` groups, which bounds the recursion depth.
* `bagW`: words of `Hybrid.bag` (packet grades in `[base,cut)`), `bagMem`.
* `recW`, `recMem`: record words (direct, or route then bag), tracking `(output A).card`.
* `rowW`, `rowMem`: every row with `schema P r q z s ds A xs` has slot word in
  `rowW P r q z s ds A.card`.
* `centersLen`, `freshLen`: a live strip of shape `σ` has `σ.1` centers and `σ.2.1` fresh labels
  (`startsCard`: centered source lanes are the starting labels), so `σ.1+σ.2.1` participants.
* `slotPoly g q f d M p σ m`: support the row words of menu `M d (p.b+p.c+p.d)` (the demand of
  the census) from `σ.1+σ.2.1` participants; coefficient `max 0 (slotValue/perm)`. `slotHyp` is `hl`.
  `wordBound` is `polynomial_bound` with this slot polynomial and any rank polynomial.

The menu is a parameter: every statement holds for every `M : Policies`. The u=1/2 menu of
`three_grid_stopping.rule` is not defined in Lean here; defining it and evaluating
`(slotPoly …).value` belong to PriceRows. No hypotheses beyond membership in `strips`; `wordBound`
takes the rank hypothesis `hr` of `polynomial_bound` unchanged.
-/

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open Reentry.Partial.Flex.Wide.Repair.Hybrid
open scoped Classical
noncomputable section

namespace Coins.Account.CarrierFinite.SlotSupport
open Colors Rolling CarrierSupply CarrierAccept PhysicalRanks
variable {H : Type} [DecidableEq H]

/-- The split sizes of one stamp of `m` labels at visit `v`: marked count `x`, unmarked `m-x`. -/
def pair (v : Visit) (m : ℕ) : Finset Sizes :=
  (range (m+1)).image fun x => [(decide v.now,x),(decide v.now,m-x)]

theorem pairMem (v : Visit) (M U : Finset H) :
    [(decide v.now,(U∩M).card),(decide v.now,(U\M).card)] ∈ pair v U.card := by
  refine mem_image.mpr ⟨(U∩M).card,mem_range.mpr (Nat.lt_succ_of_le (card_le_card inter_subset_left)),?_⟩
  have := card_sdiff_add_card_inter U M
  congr 3
  omega

/-- Route words: groups, final band, remaining quota, stop value, split sizes, labels added. -/
abbrev RouteWord := ℕ × ℕ × ℕ × ℕ × Sizes × ℕ

def routeW (q s : ℕ) (d : Fin 4) (p : Policy) : ℕ → ℕ → ℕ → ℕ → Finset RouteWord
  | 0,_,_,_ => ∅
  | f+1,j,r,g =>
    if Hybrid.feasible q s d j g then
      match Hybrid.stop p j r g with
      | some l => {(0,j,g,l,[],0)}
      | none => (range (r+1)).biUnion fun m =>
          if m = 0 ∨ (m-1)*Hybrid.capacity s d j < g then
            (pair (stampVisit s d j) m).biUnion fun sz =>
              (routeW q s d p f (Hybrid.step j r m) (r-m) (g-m*Hybrid.capacity s d j)).image fun t =>
                (t.1+1,t.2.1,t.2.2.1,t.2.2.2.1,sz ++ t.2.2.2.2.1,m+t.2.2.2.2.2)
          else ∅
    else ∅

theorem splitAppend (M : Finset H) (X Y : Stamps H) :
    splitMarks M (X ++ Y) = splitMarks M X ++ splitMarks M Y := by
  induction X with
  | nil => rfl
  | cons x X ih => obtain ⟨v,U⟩ := x; simp [splitMarks,ih]

omit [DecidableEq H] in
theorem typeAppend (X Y : Stamps H) : stType (X ++ Y) = stType X ++ stType Y := by
  simp [stType]

variable {q s : ℕ} {d : Fin 4} {p : Policy}

theorem routeMem (M : Finset H) {ys : List (Finset H)} :
    ∀ {f j r g : ℕ} {A D : Finset H} {b h l : ℕ}, Hybrid.route q s d p j r g A ys b h l D →
      ys.length < f →
      (ys.length,b,h,l,stType (splitMarks M (sortedStamps s d j r ys)),
        D.card-A.card) ∈ routeW q s d p f j r g ∧ A ⊆ D := by
  induction ys with
  | nil =>
    intro f j r g A D b h l e lt
    obtain ⟨ok,st,rfl,rfl,rfl⟩ := e
    obtain ⟨f,rfl⟩ : ∃ f', f = f'+1 := ⟨f-1,by simp at lt; omega⟩
    refine ⟨?_,subset_rfl⟩
    simp only [routeW,if_pos ok,st]
    simp [Hybrid.sortedStamps,splitMarks,stType]
  | cons U ys ih =>
    intro f j r g A D b h l e lt
    obtain ⟨ok,st,dis,size,early,tail⟩ := e
    obtain ⟨f,rfl⟩ : ∃ f', f = f'+1 := ⟨f-1,by simp at lt; omega⟩
    obtain ⟨mem,sub⟩ := ih tail (by simp at lt; omega)
    have cu : (A∪U).card = A.card+U.card := card_union_of_disjoint dis
    have dc : (A∪U).card ≤ D.card := card_le_card sub
    refine ⟨?_,subset_union_left.trans sub⟩
    simp only [routeW,if_pos ok,st]
    refine mem_biUnion.mpr ⟨U.card,mem_range.mpr (by omega),?_⟩
    rw [if_pos early]
    refine mem_biUnion.mpr ⟨_,pairMem (stampVisit s d j) M U,mem_image.mpr ⟨_,mem,?_⟩⟩
    simp only [Hybrid.sortedStamps,splitMarks,stType,List.map_cons,List.length_cons,
      List.cons_append,List.nil_append,Prod.mk.injEq,true_and]
    omega

/-- `route` uses at most `2(cut-j)+1` groups. -/
theorem routeLen {ys : List (Finset H)} :
    ∀ {j r g : ℕ} {A D : Finset H} {b h l : ℕ}, Hybrid.route q s d p j r g A ys b h l D →
      ys.length ≤ 2*(Wide.Repair.cut s d - j) + (if r = 0 then 0 else 1) := by
  induction ys with
  | nil => intro _ _ _ _ _ _ _ _ _; simp
  | cons U ys ih =>
    intro j r g A D b h l e
    obtain ⟨ok,st,_,size,_,tail⟩ := e
    have g0 : g ≠ 0 := by intro z; simp [Hybrid.stop,z] at st
    have r0 : r ≠ 0 := by intro z; simp [Hybrid.stop,z,g0] at st
    have jc := (ok (Nat.pos_of_ne_zero g0)).1
    have t := ih tail
    simp only [List.length_cons,if_neg r0]
    unfold Hybrid.step at t
    split at t
    · rename_i hm
      rw [if_pos (by omega)] at t
      omega
    · split at t <;> omega

/-- Bag words: packet grades, split sizes, labels added. -/
abbrev BagWord := List ℕ × Sizes × ℕ

def bagW (s : ℕ) (d : Fin 4) (base : ℕ) : ℕ → ℕ → Finset BagWord
  | 0,_ => {([],[],0)}
  | l+1,g => (if g = 0 then {([],[],0)} else ∅) ∪
      (if 0 < g then (Ico base (Wide.Repair.cut s d)).biUnion fun k =>
         (pair (stampVisit s d k) 1).biUnion fun sz =>
           (bagW s d base l (g-Hybrid.capacity s d k)).image fun t => (k :: t.1,sz ++ t.2.1,t.2.2+1)
       else ∅)

theorem bagMem (M : Finset H) {base : ℕ} {xs : Hybrid.Packet H} :
    ∀ {l g : ℕ} {A : Finset H}, Hybrid.bag s d base l g A xs →
      (xs.map Prod.snd,stType (splitMarks M (packetStamps s d xs)),xs.length) ∈
        bagW s d base l g ∧ (Hybrid.grow A xs).card = A.card+xs.length := by
  induction xs with
  | nil =>
    intro l g A e
    refine ⟨?_,by simp [grow]⟩
    cases l with
    | zero => simp [bagW,Hybrid.packetStamps,splitMarks,stType]
    | succ l =>
      have : g = 0 := by simpa [Hybrid.bag] using e
      simp [bagW,this,packetStamps,splitMarks,stType]
  | cons x xs ih =>
    intro l g A e
    obtain ⟨i,k⟩ := x
    cases l with
    | zero => simp [Hybrid.bag] at e
    | succ l =>
      obtain ⟨pos,out,lo,hi,tail⟩ := e
      obtain ⟨mem,card⟩ := ih tail
      refine ⟨?_,?_⟩
      · simp only [bagW]
        refine mem_union_right _ ?_
        rw [if_pos pos]
        refine mem_biUnion.mpr ⟨k,mem_Ico.mpr ⟨lo,hi⟩,mem_biUnion.mpr
          ⟨_,pairMem (stampVisit s d k) M {i},mem_image.mpr ⟨_,mem,?_⟩⟩⟩
        simp [Hybrid.packetStamps,splitMarks,stType]
      · simp only [Hybrid.grow,card,card_insert_of_notMem out,List.length_cons]
        omega

/-- Record words: sketch, split sizes, labels added. -/
abbrev RecWord := Sketch × Sizes × ℕ

def recW (q s : ℕ) (d : Fin 4) (p : Policy) (r g : ℕ) : Finset RecWord :=
  (if 0 < g then (pair (stampVisit s d 0) 1).image fun sz => (none,sz,1) else ∅) ∪
  (routeW q s d p (2*Wide.Repair.cut s d+2) 1 r g).biUnion fun t =>
    (bagW s d t.2.1 t.2.2.2.1 t.2.2.1).image fun u =>
      (some (t.1,t.2.1,t.2.2.1,t.2.2.2.1,u.1),t.2.2.2.2.1 ++ u.2.1,t.2.2.2.2.2+u.2.2)

theorem recMem (M : Finset H) {r g : ℕ} {A : Finset H} {x : Record H}
    (h : x.fits p r q s d A g) :
    (sketch x,stType (splitMarks M (x.stamps s r d)),(x.output A).card-A.card) ∈
      recW q s d p r g ∧ A.card ≤ (x.output A).card := by
  cases x with
  | direct i =>
    obtain ⟨pos,out⟩ := h
    have c : (insert i A).card = A.card+1 := card_insert_of_notMem out
    refine ⟨mem_union_left _ ?_,?_⟩
    · rw [if_pos pos]
      refine mem_image.mpr ⟨_,pairMem (stampVisit s d 0) M {i},?_⟩
      simp only [sketch,Record.stamps,Record.output,c,splitMarks,stType,
        List.map_cons,List.map_nil,Prod.mk.injEq,true_and]
      omega
    · simp only [Record.output,c]; omega
  | ordered ys b v l D xs =>
    obtain ⟨rt,bg⟩ := h
    have len := routeLen rt
    have one : (if r = 0 then 0 else 1) ≤ 1 := by split <;> omega
    obtain ⟨rm,sub⟩ := routeMem (f := 2*Wide.Repair.cut s d+2) M rt (by omega)
    obtain ⟨bm,bc⟩ := bagMem M bg
    have dc := card_le_card sub
    refine ⟨mem_union_right _ (mem_biUnion.mpr ⟨_,rm,mem_image.mpr ⟨_,bm,?_⟩⟩),?_⟩
    · simp only [sketch,Record.stamps,Record.output,splitAppend,typeAppend,bc,Prod.mk.injEq,
        true_and]
      omega
    · simp only [Record.output,bc]; omega

/-- Row words: the sketch list and the split sizes of the whole row. -/
def rowW (p : Menu) (r q z s : ℕ) : List (Fin 4) → ℕ → Finset (List Sketch × Sizes)
  | [],_ => {([],[])}
  | d::ds,c => (recW q s d (p d c) r (Wide.Repair.quota s q z d c)).biUnion fun x =>
      (rowW p r q z s ds (c+x.2.2)).image fun t => (x.1 :: t.1,x.2.1 ++ t.2)

theorem rowMem (M : Finset H) {P : Menu} {r z : ℕ} {ds : List (Fin 4)} :
    ∀ {A : Finset H} {xs : List (Record H)}, Hybrid.schema P r q z s ds A xs →
      (xs.map sketch,stType (splitMarks M (stamps s r ds xs))) ∈
        rowW P r q z s ds A.card := by
  induction ds with
  | nil =>
    intro A xs e
    cases xs with
    | nil => simp [rowW,Hybrid.stamps,splitMarks,stType]
    | cons => simp [Hybrid.schema] at e
  | cons d ds ih =>
    intro A xs e
    cases xs with
    | nil => simp [Hybrid.schema] at e
    | cons x xs =>
      obtain ⟨fit,tail⟩ := e
      obtain ⟨xm,le⟩ := recMem M fit
      have t := ih tail
      refine mem_biUnion.mpr ⟨_,xm,mem_image.mpr
        ⟨(xs.map sketch,stType (splitMarks M (Hybrid.stamps s r ds xs))),?_,?_⟩⟩
      · simpa only [show A.card+((x.output A).card-A.card) = (x.output A).card by omega] using t
      · simp only [List.map_cons,Hybrid.stamps,splitAppend,typeAppend]

/-! ### The slot polynomial for `polynomial_bound` -/

variable {n g q f d : ℕ} {M : Policies} {z : Lanes n} {p : Census} {σ : CarrierAccept.Shape}

/-- Centered lanes at the source are the labels that start the block. -/
theorem startsCard (u : Leg n) (g d : ℕ) :
    (find (u.source g d) .centered).card = ∑ i, takeBit ((u.kinds g d i).starts = true) := by
  rw [card_eq_sum_ones,find,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  simp only [takeBit,Leg.source,earlier]
  exact if_congr (stepLaws _ _ _).1 rfl rfl

theorem ribbonLen (Y : Fin n → Run) (A : Finset (Fin n)) : (ribbon Y A).length = A.card := by
  simp [ribbon]

/-- A live strip's center word has length `σ.1`. -/
theorem centersLen {t : Colors.Strip} (ht : t ∈ strips g q f d M z p σ) : t.centers.length = σ.1 := by
  obtain ⟨b,⟨⟨u,src,_,rfl⟩,_,hs⟩,rfl⟩ := mem_strips.mp ht
  subst hs src
  change (ribbon u.run (find (u.source g d) .centered)).length = _
  rw [ribbonLen,startsCard]
  rfl

/-- A live strip's fresh word has length `σ.2.1`. -/
theorem freshLen {t : Colors.Strip} (ht : t ∈ strips g q f d M z p σ) : t.fresh.length = σ.2.1 := by
  obtain ⟨b,⟨hb,_,hs⟩,rfl⟩ := mem_strips.mp ht
  subst hs
  have x : (chart g d b).real g q f d M z := ⟨b,hb,rfl⟩
  have c := (mem_powersetCard.mp (fresh_size x)).2
  change (ribbon (chart g d b).run ((chart g d b).new z)).length = _
  rw [ribbonLen,c]
  rfl

theorem centersFresh {x : Colors.Chart n} : Disjoint (find z .centered) (x.new z) := by
  apply disjoint_left.mpr
  intro i hi hj
  have a := (mem_filter.mp hi).2
  have b := (mem_filter.mp (mem_inter.mp hj).1).2
  exact Lane.noConfusion (a.symm.trans b)

/-- Every live strip's slot word is a row word of its menu, from `σ.1+σ.2.1` participants. -/
theorem slotMem {t : Colors.Strip} (ht : t ∈ strips g q f d M z p σ) :
    slots (slotKey t) ∈ rowW (M d (p.b+p.c+p.d)) g q f d t.mask (σ.1+σ.2.1) := by
  have cl := centersLen ht
  have fl := freshLen ht
  obtain ⟨b,⟨hb,hp,_⟩,rfl⟩ := mem_strips.mp ht
  have x : (chart g d b).real g q f d M z := ⟨b,hb,rfl⟩
  have pc : (participants b.Y.run).card = σ.1+σ.2.1 := by
    change (participants (chart g d b).run).card = _
    rw [participants_eq x,card_union_of_disjoint centersFresh,← cl,← fl]
    change _ = (ribbon _ _).length + (ribbon _ _).length
    rw [ribbonLen,ribbonLen]
  obtain ⟨u,_,val,rfl⟩ := hb
  subst hp
  obtain ⟨_,_,sch,_⟩ := val
  rw [← pc]
  exact rowMem _ sch

/-- The slot polynomial: row words of `σ.1+σ.2.1` participants, coefficient `slotValue/perm`. -/
def slotPoly (g q f d : ℕ) (M : Policies) (p : Census) (σ : CarrierAccept.Shape) (m : Mask) :
    Polynomial SlotWord where
  support := rowW (M d (p.b+p.c+p.d)) g q f d m (σ.1+σ.2.1)
  coeff w := max 0 (slotValue d g m w.1 w.2 / (perm w.2 : ℚ))
  nn _ _ := le_max_left _ _

theorem slotHyp : ∀ (z : Lanes n) p σ t, t ∈ strips g q f d M z p σ →
    slots (slotKey t) ∈ (slotPoly g q f d M p σ t.mask).support ∧
      slotFee (slotKey t) ≤ (slotPoly g q f d M p σ t.mask).coeff (slots (slotKey t)) := by
  intro z p σ t ht
  refine ⟨slotMem ht,?_⟩
  change _ ≤ max 0 _
  rw [slotFee_closed ht]
  exact le_max_right _ _

/-- `BinBound` from any rank polynomial, with the slot polynomial supplied here. -/
theorem wordBound (R : CarrierAccept.Shape → Mask → Polynomial RankWord)
    (hr : ∀ (z : Lanes n) p σ t, t ∈ strips g q f d M z p σ →
      runs (rankKey t) ∈ (R σ t.mask).support ∧
      rankFee σ (rankKey t) ≤ (R σ t.mask).coeff (runs (rankKey t))) :
    BinBound (n:=n) g q f d M
      (fun p σ => ∑ m ∈ masks, (R σ m).value * (slotPoly g q f d M p σ m).value) :=
  polynomial_bound n g q f d M R (fun p σ m => slotPoly g q f d M p σ m) hr slotHyp

end Coins.Account.CarrierFinite.SlotSupport
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
#print axioms Coins.Account.CarrierFinite.SlotSupport.routeMem
#print axioms Coins.Account.CarrierFinite.SlotSupport.routeLen
#print axioms Coins.Account.CarrierFinite.SlotSupport.bagMem
#print axioms Coins.Account.CarrierFinite.SlotSupport.recMem
#print axioms Coins.Account.CarrierFinite.SlotSupport.rowMem
#print axioms Coins.Account.CarrierFinite.SlotSupport.startsCard
#print axioms Coins.Account.CarrierFinite.SlotSupport.centersLen
#print axioms Coins.Account.CarrierFinite.SlotSupport.freshLen
#print axioms Coins.Account.CarrierFinite.SlotSupport.slotMem
#print axioms Coins.Account.CarrierFinite.SlotSupport.slotHyp
#print axioms Coins.Account.CarrierFinite.SlotSupport.wordBound
