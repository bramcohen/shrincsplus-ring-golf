import Uniform2754ChainThreeSlotSupport

/-!
Statement and proofs; built by the lead before landing.

New module (no old counterpart). Three-grid brief **WordSupply**, rank part
(`docs/reduction/ThreeGridLeanPlan.md`: "Bound the mass in each shape by the rank, marker and
routing sum"), and the assembled bound. It is the Lean form of `ranks(name,k,a)` in
`docs/reduction/scripts/three_grid_exact.py` ("Möbius inversion of failure on a superset into
exact holesRow"): direct survivor products, superset inversion, division by `a!`.

* One participant (`hit`, `miss`): at shared digit `c`, `miss j r c S` is the probability over
  the participant's own digit that a run `r` bids above `c` at no slot of `S`.
* `maskSet`, `holeToFinset`: the mask event `m = holesRow j Y y` is equality of hole sets.
* `moebius`: `[H = T] = ∑_{S ⊇ T} (-1)^{|S|-|T|} [S ⊆ H]` on subsets of `Fin 4`.
* `supersetProd`: `[S ⊆ holes]` is the product over participants of "misses all of `S`".
  `piMean`: independent coordinates average to the product of averages.
* `rowMean`: the rank mean `avg_y [m = holesRow j Y y]` equals the shared-digit average of
  `∑_{S ⊇ m} (-1)^{|S|-|m|} ∏_{participants} miss`.
* `rankCoef d m w`: that expression for a run word `w = (centers, fresh)`, times the product of
  `runPart`. `rankClosed`: every live strip has `t.w.rank = rankCoef d t.mask (t.centers,t.fresh)`.
* `rankPoly d σ m`: support the run words over `runList4` of lengths `σ.1` and `σ.2.1`
  (`SlotSupport.centersLen`, `freshLen`), coefficient `max 0 (rankCoef/σ.2.1!)`. `rankHyp` is the
  hypothesis `hr` of `CarrierWordBound.polynomial_bound`.
* `wordSupply`: `BinBound g q f d M` for the table
  `p σ ↦ ∑_{m ∈ masks} (rankPoly d σ m).value * (slotPoly g q f d M p σ m).value`.

No hypotheses: `wordSupply` holds for every `g q f d` and every menu `M`. Evaluating the two
values for the u=1/2 menu is PriceRows. The named-B admission count (`m−e ≥ ℓ`) is
`Uniform2754ChainThreeNamedLink`; it restricts which shapes reach the first roll and is applied
there, not here.
-/

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section

namespace Coins.Account.CarrierFinite.RankSupport
open Colors Rolling CarrierSupply CarrierAccept PhysicalRanks Paired Wide.Repair.Hybrid Paths SlotSupport
variable {n g q f d : ℕ} {M : Policies} {z : Lanes n} {p : Census} {σ : CarrierAccept.Shape}

/-! ### One participant at one shared digit -/

/-- Participant digit `x` bids above the shared digit `c` at slot `e`. -/
def hit (j : Fin 11) (r : Run) (c x : Fin (radix j.val)) (e : Fin 4) : Prop :=
  digitAt j.val c (4*j.val+e.val) <
    (r.atSlot e.val).bid (digitAt j.val c (4*j.val+e.val)) (digitAt j.val x (4*j.val+e.val))

/-- The probability that a participant with run `r` misses every slot of `S`. -/
def miss (j : Fin 11) (r : Run) (c : Fin (radix j.val)) (S : Finset (Fin 4)) : ℚ :=
  avg (fun x : Fin (radix j.val) => Masks.ind (∀ e ∈ S, ¬ hit j r c x e))

def holeSet (j : Fin 11) (Y : Fin n → Run) (y : Paired.Row (Fin n) j) : Finset (Fin 4) :=
  univ.filter fun e => ¬ ∃ i ∈ participants Y, hit j (Y i) y.2 (y.1 i) e

theorem allSlots : ∀ e : Fin 4, e ∈ ([0,1,2,3] : List (Fin 4)) := by decide

theorem holeToFinset (j : Fin 11) (Y : Fin n → Run) (y : Paired.Row (Fin n) j) :
    (holesRow j Y y).toFinset = holeSet j Y y := by
  ext e
  rw [List.mem_toFinset,holesRow,List.mem_filter,holeSet,Finset.mem_filter]
  simp only [allSlots e,true_and,Finset.mem_univ,decide_eq_true_eq,hit]

theorem filterEq (P Q : Fin 4 → Bool) :
    ([0,1,2,3] : List (Fin 4)).filter P = ([0,1,2,3] : List (Fin 4)).filter Q ↔ ∀ e, P e = Q e := by
  constructor
  · intro h e
    have k := congrArg (e ∈ ·) h
    simp only [List.mem_filter,allSlots e,true_and,eq_iff_iff] at k
    exact Bool.eq_iff_iff.mpr k
  · intro h
    exact List.filter_congr (fun e _ => h e)

theorem maskSet (j : Fin 11) (Y : Fin n → Run) (y₀ y : Paired.Row (Fin n) j) :
    Masks.ind (holesRow j Y y₀ = holesRow j Y y) = Masks.ind (holeSet j Y y = holeSet j Y y₀) := by
  suffices k : (holesRow j Y y₀ = holesRow j Y y) ↔ (holeSet j Y y = holeSet j Y y₀) by
    unfold Masks.ind; simp only [k]; split_ifs <;> rfl
  unfold holesRow
  rw [filterEq]
  constructor
  · intro h
    ext e
    have k := h e
    simp only [holeSet,mem_filter,mem_univ,true_and]
    simp only [decide_eq_decide] at k
    exact k.symm
  · intro h e
    have k := congrArg (e ∈ ·) h
    simp only [holeSet,mem_filter,mem_univ,true_and,eq_iff_iff] at k
    simp only [decide_eq_decide,hit] at k ⊢
    exact k.symm

/-! ### Möbius inversion over the subsets of `Fin 4` -/

theorem moebius (T H : Finset (Fin 4)) :
    Masks.ind (H = T) =
      ∑ S, (if T ⊆ S then (-1:ℚ)^(S.card-T.card) else 0) * Masks.ind (S ⊆ H) := by
  have e : ∀ S : Finset (Fin 4), (if T ⊆ S then (-1:ℚ)^(S.card-T.card) else 0) * Masks.ind (S ⊆ H) =
      if T ⊆ S ∧ S ⊆ H then (-1:ℚ)^(S.card-T.card) else 0 := by
    intro S
    unfold Masks.ind
    by_cases a : T ⊆ S <;> by_cases b : S ⊆ H <;> simp [a,b]
  simp_rw [e]
  rw [← sum_filter]
  by_cases th : T ⊆ H
  · have img : univ.filter (fun S : Finset (Fin 4) => T ⊆ S ∧ S ⊆ H) =
        (H \ T).powerset.image (T ∪ ·) := by
      ext S
      simp only [mem_filter,mem_univ,true_and,mem_image,mem_powerset]
      constructor
      · rintro ⟨a,b⟩
        refine ⟨S \ T,sdiff_subset_sdiff b subset_rfl,?_⟩
        exact union_sdiff_of_subset a
      · rintro ⟨U,u,rfl⟩
        exact ⟨subset_union_left,union_subset th (u.trans sdiff_subset)⟩
    have dis : ∀ U ∈ (H \ T).powerset, Disjoint T U := fun U u =>
      disjoint_of_subset_right (mem_powerset.mp u) disjoint_sdiff
    rw [img,sum_image]
    · have k : ∀ U ∈ (H \ T).powerset, (-1:ℚ)^((T ∪ U).card-T.card) = (-1:ℚ)^U.card := by
        intro U u
        rw [card_union_of_disjoint (dis U u),Nat.add_sub_cancel_left]
      rw [sum_congr rfl k]
      have z := congrArg (Int.cast : ℤ → ℚ) (Finset.sum_powerset_neg_one_pow_card (x := H \ T))
      push_cast at z
      rw [z]
      have k : H \ T = ∅ ↔ H = T := by
        rw [sdiff_eq_empty_iff_subset]
        exact ⟨fun h => subset_antisymm h th,fun h => h ▸ subset_rfl⟩
      unfold Masks.ind
      simp only [k]
      split_ifs <;> rfl
    · intro U u V v eq
      have a := dis U u
      have b := dis V v
      have := congrArg (· \ T) eq
      simpa [union_sdiff_left,a.sdiff_eq_right,b.sdiff_eq_right] using this
  · have empty : univ.filter (fun S : Finset (Fin 4) => T ⊆ S ∧ S ⊆ H) = ∅ := by
      ext S
      simp only [mem_filter,mem_univ,true_and,notMem_empty,iff_false,not_and]
      exact fun a b => th (a.trans b)
    rw [empty,sum_empty]
    have k : ¬ H = T := by rintro rfl; exact th subset_rfl
    unfold Masks.ind
    simp only [k,if_false]

/-! ### Independence across participants -/

theorem supersetProd (j : Fin 11) (Y : Fin n → Run) (y : Paired.Row (Fin n) j) (S : Finset (Fin 4)) :
    Masks.ind (S ⊆ holeSet j Y y) =
      ∏ i ∈ participants Y, Masks.ind (∀ e ∈ S, ¬ hit j (Y i) y.2 (y.1 i) e) := by
  have k : S ⊆ holeSet j Y y ↔ ∀ i ∈ participants Y, ∀ e ∈ S, ¬ hit j (Y i) y.2 (y.1 i) e := by
    simp only [subset_iff,holeSet,mem_filter,mem_univ,true_and,not_exists,not_and]
    exact ⟨fun h i hi e he => h he i hi,fun h e he i hi => h i hi e he⟩
  unfold Masks.ind
  by_cases a : ∀ i ∈ participants Y, ∀ e ∈ S, ¬ hit j (Y i) y.2 (y.1 i) e
  · rw [if_pos (k.mpr a)]
    exact (prod_eq_one fun i hi => if_pos (a i hi)).symm
  · simp only [not_forall,not_not,exists_prop] at a
    obtain ⟨i,hi,e,he,ht⟩ := a
    have nk : ¬ S ⊆ holeSet j Y y := fun h => k.mp h i hi e he ht
    rw [if_neg nk]
    exact (prod_eq_zero hi (if_neg fun h' => h' e he ht)).symm

theorem piMean {X : Type} [Fintype X] [Nonempty X] (A : Finset (Fin n)) (F : Fin n → X → ℚ) :
    avg (fun y : Fin n → X => ∏ i ∈ A, F i (y i)) = ∏ i ∈ A, avg (F i) := by
  let G : Fin n → X → ℚ := fun i x => if i ∈ A then F i x else 1
  have e1 : ∀ y : Fin n → X, ∏ i ∈ A, F i (y i) = ∏ i, G i (y i) := by
    intro y
    simp only [G]
    rw [prod_ite_mem,univ_inter]
  have e2 : ∏ i ∈ A, avg (F i) = ∏ i, avg (G i) := by
    have k : ∀ i, avg (G i) = if i ∈ A then avg (F i) else 1 := by
      intro i
      by_cases h : i ∈ A <;> simp [G,h,avgConst]
    simp only [k]
    rw [prod_ite_mem,univ_inter]
  rw [e2]
  simp_rw [e1]
  unfold avg
  rw [← Fintype.prod_sum (fun i x => G i x),prod_div_distrib,prod_const,card_univ,
    Fintype.card_fin,Fintype.card_fun,Fintype.card_fin]
  push_cast
  rfl

instance (j : Fin 11) : Nonempty (Fin (radix j.val)) :=
  ⟨⟨0,by unfold radix; split_ifs <;> norm_num⟩⟩

/-- The rank mean as a shared-digit average of a signed sum of products of miss rates. -/
theorem rowMean (j : Fin 11) (Y : Fin n → Run) (y₀ : Paired.Row (Fin n) j) :
    avg (fun y => Masks.ind (holesRow j Y y₀ = holesRow j Y y)) =
      avg (fun c : Fin (radix j.val) => ∑ S, (if holeSet j Y y₀ ⊆ S then
        (-1:ℚ)^(S.card-(holeSet j Y y₀).card) else 0) * ∏ i ∈ participants Y, miss j (Y i) c S) := by
  simp_rw [maskSet,moebius _ (holeSet j Y _),supersetProd]
  rw [avgCongr (Equiv.prodComm _ _),avgProd]
  congr 1
  funext c
  rw [avgSeries]
  refine sum_congr rfl fun S _ => ?_
  rw [avgTimes]
  congr 1
  exact piMean (participants Y) (fun i x => Masks.ind (∀ e ∈ S, ¬ hit j (Y i) c x e))

/-! ### The rank coefficient of a run word -/

def survive (j : Fin 11) (T : Finset (Fin 4)) (w : List Run) (c : Fin (radix j.val)) : ℚ :=
  ∑ S, (if T ⊆ S then (-1:ℚ)^(S.card-T.card) else 0) * (w.map fun r => miss j r c S).prod

/-- The closed-form rank of a strip with run word `w` and mask `m` at date `d`. -/
def rankCoef (d : ℕ) (m : Mask) (w : RankWord) : ℚ :=
  if h : d/4 < 11 then
    avg (fun c => survive ⟨d/4,h⟩ m.toFinset (w.1 ++ w.2) c) * ((w.1 ++ w.2).map runPart).prod
  else 0

theorem ribbonProd (Y : Fin n → Run) (A : Finset (Fin n)) (F : Run → ℚ) :
    ((ribbon Y A).map F).prod = ∏ i ∈ A, F (Y i) := by
  unfold ribbon
  rw [List.map_map,show (∏ i ∈ A, F (Y i)) = ∏ i ∈ (A.sort (· ≤ ·)).toFinset, F (Y i) by
    rw [sort_toFinset],List.prod_toFinset _ (sort_nodup _ _)]
  rfl

theorem rankClosed {t : Colors.Strip} (ht : t ∈ strips g q f d M z p σ) :
    t.w.rank = rankCoef d t.mask (t.centers,t.fresh) := by
  obtain ⟨b,⟨hb,_,_⟩,rfl⟩ := mem_strips.mp ht
  have x : (chart g d b).real g q f d M z := ⟨b,hb,rfl⟩
  have pe := participants_eq x
  obtain ⟨u,_,val,rfl⟩ := hb
  obtain ⟨_,_,_,_,j,hj,y₀,hm⟩ := val
  change (body u).ranks d = rankCoef d u.mask
    (ribbon u.run (find z .centered),ribbon u.run ((chart g d (groupOf g d u)).new z))
  change participants u.run = find z .centered ∪ (chart g d (groupOf g d u)).new z at pe
  have h : d/4 < 11 := by omega
  have jj : (⟨d/4,h⟩ : Fin 11) = j := Fin.ext (by simp only; omega)
  have prodC (F : Run → ℚ) :
      ((ribbon u.run (find z .centered) ++ ribbon u.run ((chart g d (groupOf g d u)).new z)).map F).prod =
        ∏ i ∈ participants u.run, F (u.run i) := by
    rw [List.map_append,List.prod_append,ribbonProd,ribbonProd,← prod_union centersFresh,pe]
  unfold Body.ranks Leg.rankMass rankCoef
  rw [dif_pos h,dif_pos h,jj]
  change avg (fun y => Masks.ind (u.mask = holesRow j u.run y)) * _ = _
  rw [hm,rowMean,holeToFinset,prodC runPart]
  congr 1
  · congr 1
    funext c
    unfold survive
    exact sum_congr rfl fun S _ => by rw [prodC]
  · refine (prod_subset (subset_univ _) (fun i _ hi => ?_)).symm
    simp only [participants,mem_filter,mem_univ,true_and,not_not] at hi
    simp only [runPart]
    exact if_pos hi

/-! ### The rank polynomial -/

/-- Run words of length `k` over `runList4`. -/
def wordsOf : ℕ → Finset (List Run)
  | 0 => {[]}
  | k+1 => runList4.biUnion fun r => (wordsOf k).image (r :: ·)

theorem wordsMem : ∀ l : List Run, (∀ r ∈ l, r ∈ runList4) → l ∈ wordsOf l.length
  | [],_ => mem_singleton_self _
  | r::l,h => mem_biUnion.mpr ⟨r,h r List.mem_cons_self,
      mem_image.mpr ⟨l,wordsMem l (fun s hs => h s (List.mem_cons_of_mem _ hs)),rfl⟩⟩

theorem ribbonRuns {t : Colors.Strip} (ht : t ∈ strips g q f d M z p σ) :
    (∀ r ∈ t.centers, r ∈ runList4) ∧ ∀ r ∈ t.fresh, r ∈ runList4 := by
  obtain ⟨b,⟨hb,_,_⟩,rfl⟩ := mem_strips.mp ht
  have x : (chart g d b).real g q f d M z := ⟨b,hb,rfl⟩
  have pe := participants_eq x
  obtain ⟨u,_,val,rfl⟩ := hb
  obtain ⟨tr,_⟩ := val
  change participants u.run = find z .centered ∪ (chart g d (groupOf g d u)).new z at pe
  have key : ∀ i ∈ participants u.run, u.run i ∈ runList4 := by
    intro i hi
    have k := Fintype.mem_piFinset.mp tr i
    rwa [if_pos hi] at k
  have rib : ∀ A ⊆ participants u.run, ∀ r ∈ ribbon u.run A, r ∈ runList4 := by
    intro A sub r hr
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
    exact key i (sub ((mem_sort _).mp hi))
  exact ⟨rib _ (pe ▸ subset_union_left),rib _ (pe ▸ subset_union_right)⟩

/-- The rank polynomial: run words of lengths `σ.1` and `σ.2.1`, coefficient `rankCoef / σ.2.1!`. -/
def rankPoly (d : ℕ) (σ : CarrierAccept.Shape) (m : Mask) : Polynomial RankWord where
  support := wordsOf σ.1 ×ˢ wordsOf σ.2.1
  coeff w := max 0 (rankCoef d m w / (σ.2.1.factorial : ℚ))
  nn _ _ := le_max_left _ _

theorem rankHyp : ∀ (z : Lanes n) p σ t, t ∈ strips g q f d M z p σ →
    runs (rankKey t) ∈ (rankPoly d σ t.mask).support ∧
      rankFee σ (rankKey t) ≤ (rankPoly d σ t.mask).coeff (runs (rankKey t)) := by
  intro z p σ t ht
  obtain ⟨rc,rf⟩ := ribbonRuns ht
  refine ⟨mem_product.mpr ⟨?_,?_⟩,?_⟩
  · change t.centers ∈ _
    rw [← centersLen ht]
    exact wordsMem _ rc
  · change t.fresh ∈ _
    rw [← freshLen ht]
    exact wordsMem _ rf
  · change t.w.rank / _ ≤ max 0 (rankCoef d t.mask (t.centers,t.fresh) / _)
    rw [rankClosed ht]
    exact le_max_right _ _

/-- WordSupply: the grouped table bound from the closed-form rank and slot polynomials. -/
theorem wordSupply :
    BinBound (n:=n) g q f d M
      (fun p σ => ∑ m ∈ masks, (rankPoly d σ m).value * (slotPoly g q f d M p σ m).value) :=
  wordBound (fun σ m => rankPoly d σ m) rankHyp

end Coins.Account.CarrierFinite.RankSupport
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
#print axioms Coins.Account.CarrierFinite.RankSupport.maskSet
#print axioms Coins.Account.CarrierFinite.RankSupport.moebius
#print axioms Coins.Account.CarrierFinite.RankSupport.supersetProd
#print axioms Coins.Account.CarrierFinite.RankSupport.piMean
#print axioms Coins.Account.CarrierFinite.RankSupport.rowMean
#print axioms Coins.Account.CarrierFinite.RankSupport.rankClosed
#print axioms Coins.Account.CarrierFinite.RankSupport.rankHyp
#print axioms Coins.Account.CarrierFinite.RankSupport.wordSupply
