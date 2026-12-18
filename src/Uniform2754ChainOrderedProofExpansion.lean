import Uniform2754ChainLateProofEarlier
import Uniform2754ChainOrderedProofPruned
import Uniform2754ChainOrderedProofLineup
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial Reentry.Paired
variable {p : Fin 44} {m : Fin 9}

def asOption {I : Type} : I ↪ Option I := ⟨some,Option.some_injective _⟩

theorem mapChoices {I J : Type} [Fintype I] [DecidableEq J] (e : I ↪ J) :
    (univ.map e).powerset = univ.powerset.image (fun s : Finset I => s.map e) := by
  symm
  apply eq_of_subset_of_card_le
  · intro s hs
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hs
    exact mem_powerset.mpr (map_subset_map.mpr (mem_powerset.mp ht))
  rw [card_image_of_injective _ (Finset.map_injective e),card_powerset,card_powerset,card_map]

theorem sumChoice {I J : Type} [Fintype I] [DecidableEq J] (e : I ↪ J) (R V : Finset J)
    (r : J → ℚ) (f : I → ℚ) (a : ℕ) (eq : R=univ.map e) (same : ∀ i,r (e i)=f i) :
    menuFee R V r a =
      ∑ S ∈ (univ : Finset I).powerset,(∏ i ∈ S,f i) *
        ∑ u ∈ range (V.card+1), ((S.card+u).descFactorial S.card:ℚ) *
          orderedCost V r u * normalized a (S.card+u) := by
  rw [menuFee,eq,mapChoices,sum_image (Finset.map_injective e).injOn]
  simp only [prod_map,same,card_map]

def liftedStatus (xs : List (Cover.Mark (Fin n))) (z : Cover.Mark (Fin n))
    (live : Finset (Fin n)) (s : Status) (i : Option (Fin n)) :=
  i.elim s fun a => if a=z.key then .pending else ticketStatus xs live a

def liftedRate (v : Population k n p.val x) (xs : List (Cover.Mark (Fin n)))
    (z : Cover.Mark (Fin n)) (live : Finset (Fin n)) (s : Status) (i : Option (Fin n)) :=
  i.elim (liveRate s) fun a => if a=z.key then oldFee p z.i else ticketRate v xs live a

def untagged (xs : List (Cover.Mark (Fin n))) (live : Finset (Fin n)) (s : Status) :=
  (univ.filter fun i : Option (Fin n) => i.elim (¬s.live=true) (fun a => a ∉ owners xs ∧ a ∉ live))

theorem taggedRate (v : Population k n p.val x) (z : Cover.Mark (Fin n)) (live : Finset (Fin n))
    (s : Status) (m : z ∈ xs) :
    withRole z.key p z.i (ticketStatus xs live) (ticketRate v xs live) s =
    menuFee ((owners xs).map asOption) (untagged xs live s)
      (liftedRate v xs z live s) (Flex.centers (liftedStatus xs z live s)).card := by
  apply foldTrail
  · ext i
    cases i with
    | none => simp [Flex.others,liftedStatus,untagged,asOption]
    | some a =>
      have own := owns m
      by_cases e : a=z.key
      · subst a
        simp [Flex.others,liftedStatus,untagged,asOption,own,Status.live]
      by_cases ha : a ∈ owners xs <;> by_cases hl : a ∈ live <;>
        simp [Flex.others,liftedStatus,untagged,asOption,e,ha,hl,ticketStatus,Status.live]
  rw [disjoint_left]
  intro i hi hj
  obtain ⟨a,ha,rfl⟩ := mem_map.mp hi
  simpa [untagged,asOption,ha] using hj
#print axioms taggedRate

variable {g : List Tile}

theorem imageOwners (L : Lineup p g xs) (he : xs.map Cover.forget=g) :
    owners xs=univ.map L.key := by
  have len : xs.length=g.length := by rw [←he,List.length_map]
  ext a
  constructor
  · intro ha
    obtain ⟨u,eq⟩ := List.mem_iff_get.mp (headSpec a ha).1
    obtain ⟨r,er,tr⟩ := L.track (Fin.cast len u)
    have same : r=u := Fin.ext er
    subst r
    exact mem_map.mpr ⟨Fin.cast len u,mem_univ _,tr.symm.trans
      ((congrArg Cover.Mark.key eq).trans (headSpec a ha).2.1)⟩
  intro ha
  obtain ⟨i,_,rfl⟩ := mem_map.mp ha
  exact L.mem i

theorem exactRate (L : Lineup p g xs) (he : xs.map Cover.forget=g)
    (v : Population k n p.val x) {z : Cover.Mark (Fin n)} (last : xs.getLast?=some z)
    (e : realization k x p.val h b xs) (height : h≤11) (short : xs.length≤10) (long : 3≤xs.length)
    (live : Finset (Fin n)) (s : Status) (i : Fin g.length) :
    liftedRate v xs z live s (some (L.key i)) = fee p g i := by
  have len : xs.length=g.length := by rw [←he,List.length_map]
  obtain ⟨u,hu,eq⟩ := L.track i
  have same : Cover.forget (xs.get u)=g.get i := by
    subst g
    have cu : u=Fin.cast (show (xs.map Cover.forget).length=xs.length from List.length_map _) i := Fin.ext hu
    rw [cu]
    simp only [List.get_eq_getElem,List.getElem_map,Fin.val_cast]
  let a : Fin xs.length := ⟨xs.length-1,by omega⟩
  have la : xs.get a=z := by
    have ne : xs≠[] := by intro r;rw [r,List.length_nil] at long;omega
    rw [List.getLast?_eq_some_getLast ne] at last
    exact (List.getLast_eq_getElem ne).symm.trans (Option.some.inj last)
  have iff : L.key i=z.key ↔ i.val+1=g.length := by
    rw [←eq,←la,(Cover.distinct e height (by omega)).eq_iff,Fin.ext_iff]
    unfold a
    simp only
    omega
  have id := exactIndex e height short u
  rw [eq,hu] at id
  have link : (heads xs (L.key i)).i=(g.get i).1 := by
    rw [←uniqueHead e height short (xs.get u) (List.get_mem _ _) eq,←same]
    rfl
  simp only [liftedRate,Option.elim,ticketRate,if_pos (L.mem i),fee,used,ownerRate,id,link]
  split
  next q =>
    have right := iff.mp q
    have hl : (g.get i).1=z.i := by rw [←same,show u=a from Fin.ext (by unfold a;simp only;omega),la];rfl
    rw [if_pos right,hl,farAge,if_neg (by omega)]
    rfl
  next q => rw [if_neg (mt iff.mpr q),Nat.add_zero]
#print axioms exactRate

theorem profileSum (L : Lineup p g xs) (he : xs.map Cover.forget=g)
    (v : Population k n p.val x) {z : Cover.Mark (Fin n)} (last : xs.getLast?=some z)
    (e : realization k x p.val h b xs) (height : h≤11) (short : xs.length≤10) (long : 3≤xs.length)
    (live : Finset (Fin n)) (s : Status) :
    withRole z.key p z.i (ticketStatus xs live) (ticketRate v xs live) s =
    let V := untagged xs live s
    let r := liftedRate v xs z live s
    let a := (Flex.centers (liftedStatus xs z live s)).card
    ∑ S ∈ (univ : Finset (Fin g.length)).powerset,(∏ i ∈ S,fee p g i) *
        ∑ u ∈ range (V.card+1), ((S.card+u).descFactorial S.card:ℚ) *
          orderedCost V r u * normalized a (S.card+u) := by
  rw [taggedRate v z live s (List.mem_of_getLast? last)]
  apply sumChoice (L.key.trans asOption)
  · rw [imageOwners L he,map_map]
  exact exactRate L he v last e height short long live s
#print axioms profileSum

def spareRate (a : Option (Fin n)) : ℚ :=
  a.elim (1/2^8) fun i => if i ∈ v.C then 1/2^8 else ratePer v i

def spares (S live : Finset (Fin n)) (s : Status) :=
  univ.filter fun i : Option (Fin n) => i.elim (¬s.live=true) (fun a => a ∉ S ∧ a ∉ live)

def centerCount (S live : Finset (Fin n)) (s : Status) :=
  (univ.filter fun i : Option (Fin n) => i.elim (s.live=true) (fun a => a ∉ S ∧ a ∈ live)).card

theorem plainCenters (live : Finset (Fin n)) (s : Status) (z : Cover.Mark (Fin n)) (m : z ∈ xs) :
    (Flex.centers (liftedStatus xs z live s)).card = centerCount (owners xs) live s := by
  unfold centerCount
  apply congrArg Finset.card
  ext i
  unfold Flex.centers
  simp only [mem_filter,mem_univ,true_and]
  cases i with
  | none => simp [Flex.centers,liftedStatus]
  | some a =>
    have own := owns m
    by_cases e : a=z.key
    · subst a
      simp [Flex.centers,liftedStatus,own,Status.live]
    by_cases ha : a ∈ owners xs <;> by_cases hl : a ∈ live <;>
      simp [Flex.centers,liftedStatus,e,ha,hl,ticketStatus,Status.live]

theorem plainCost (v : Population k n p.val x) (live : Finset (Fin n)) (s : Status)
    (z : Cover.Mark (Fin n)) (m : z ∈ xs) (u : ℕ) :
    orderedCost (untagged xs live s) (liftedRate (p:=p) v xs z live s) u =
      orderedCost (spares (owners xs) live s) (spareRate v) u := by
  unfold orderedCost subsetCost
  congr 1
  apply sum_congr rfl
  intro S hS
  apply prod_congr rfl
  intro i hi
  have test := (mem_filter.mp ((mem_powersetCard.mp hS).1 hi)).2
  cases i with
  | none =>
    cases s <;> simp_all only [Option.elim,Status.live,not_true_eq_false,liftedRate,liveRate,spareRate]
    all_goals simp
  | some a =>
    change a ∉ owners xs ∧ a ∉ live at test
    have ne : a ≠ z.key := by intro eq; exact test.1 (eq.symm ▸ owns m)
    simp only [liftedRate,Option.elim,if_neg ne,ticketRate,if_neg test.1,if_neg test.2,spareRate]
#print axioms plainCost
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial Reentry.Paired
variable {p : Fin 44} {m : Fin 9} {g : List Tile}

structure Rates where
  selected : ℚ
  joins : ℚ
  away : ℚ
  fresh : ℚ
deriving DecidableEq

def rates (a : Fin n) : Rates :=
  ⟨v.unit a,if ready v a then 1/2^(min 11 (36-begins v a)) else 0,
    if a ∈ v.C then 1-1/2^(36-(j+1)) else 1,spareRate v (some a)⟩

def renewal (W : Fin n → Rates) (s : Option (Fin n)) := s.elim (1/2^8) fun i => (W i).fresh

def panel (p : Fin 44) (g : List Tile) (S live : Finset (Fin n)) (s : Status) (W : Fin n → Rates) :=
  let V := spares S live s
  let a := centerCount S live s
  ∑ B ∈ (univ : Finset (Fin g.length)).powerset,(∏ i ∈ B,fee p g i) *
        ∑ u ∈ range (V.card+1), ((B.card+u).descFactorial B.card:ℚ) *
          orderedCost V (renewal W) u * normalized a (B.card+u)

theorem rolePanel (L : Lineup p g xs) (he : xs.map Cover.forget=g)
    (v : Population k n p.val x) {z : Cover.Mark (Fin n)} (last : xs.getLast?=some z)
    (e : realization k x p.val h b xs) (height : h≤11) (short : xs.length≤10) (long : 3≤xs.length)
    (live : Finset (Fin n)) (s : Status) :
    withRole z.key p z.i (ticketStatus xs live) (ticketRate v xs live) s =
      panel p g (owners xs) live s (rates v) := by
  rw [profileSum L he v last e height short long live s]
  have hz := List.mem_of_getLast? last
  have eq : renewal (rates v)=spareRate v := by funext i;cases i <;> rfl
  unfold panel
  dsimp only
  simp_rw [plainCenters live s z hz,plainCost v live s z hz,eq]
  <;> rfl

def channel (W : Fin n → Rates) (S live : Finset (Fin n)) (i : Fin n) :=
  if i ∈ S then (1:ℚ) else if i ∈ live then (W i).joins else (W i).away

def localPanel (p : Fin 44) (g : List Tile) (W : Fin n → Rates) (S live : Finset (Fin n)) :=
  (∏ a, channel W S live a)*2^(p.val+1+generation g-36) *
    (panel p g S live .centered W + ((2:ℚ)^(36-(p.val+1))-1)*panel p g S live .pending W) /
       2^(36-(p.val+1))

def panelPrice (p : Fin 44) (g : List Tile) (W : Fin n → Rates) (S : Finset (Fin n)) :=
  let J := (∏ a ∈ S,(W a).selected) * ∑ live ∈ Sᶜ.powerset,localPanel p g W S live
  if p=35 ∧ 0 < generation g then J/2 else J

theorem summedPanels (L : Lineup p g xs) (he : xs.map Cover.forget=g)
    (v : Population k n p.val x) {z : Cover.Mark (Fin n)} (last : xs.getLast?=some z)
    (e : realization k x p.val h b xs) (height : h≤11) (short : xs.length≤10) (long : 3≤xs.length) :
    (∑ live ∈ pruned v xs,switchFee (p:=p) v xs z live) =
      ∑ live ∈ ((owners xs)ᶜ).powerset,localPanel p g (rates v) (owners xs) live := by
  have gen : generation g=z.i := by
    simp only [←he,generation,List.getLast?_map,last,Option.map_some,Option.getD_some]
    rfl
  calc
    _ = ∑ live ∈ pruned v xs,localPanel p g (rates v) (owners xs) live := by
      apply sum_congr rfl
      intro live hL
      have ok := (mem_filter.mp hL).2
      have rebateEq (a : Fin n) : channel (rates v) (owners xs) live a = rebate v xs live a := by
        unfold channel rebate
        by_cases ha : a ∈ owners xs
        · simp only [if_pos ha]
        by_cases hl : a ∈ live
        · simp only [if_neg ha,if_pos hl,rates,if_pos (ok a hl)]
        simp only [if_neg ha,if_neg hl,rates]
      unfold switchFee localPanel
      dsimp only
      simp_rw [rebateEq,gen,rolePanel L he v last e height short long live]
    _ = _ := by
      apply sum_subset (filter_subset _ _)
      intro live hl ex
      have bad : ¬∀ a ∈ live,ready v a := fun h => ex (mem_filter.mpr ⟨hl,h⟩)
      push Not at bad
      obtain ⟨a,ha,fail⟩ := bad
      have ne : a ∉ owners xs := mem_compl.mp (mem_powerset.mp hl ha)
      have zero : channel (rates v) (owners xs) live a=0 := by
        simp only [channel,if_neg ne,if_pos ha,rates,if_neg fail]
      unfold localPanel
      rw [prod_eq_zero (mem_univ a) zero,zero_mul,zero_mul,zero_div]

theorem massPanel (v : Population k n p.val x) (e : xs ∈ batches (p:=p) v m)
    (ord : ordered p m) (hi : p.val <36) :
    netMass (p:=p) v xs = panelPrice p (xs.map Cover.forget) (rates v) (owners xs) := by
  obtain ⟨len,b,_,act⟩ := batchSpec (p:=p) v e
  have short : xs.length ≤ 10 := by
    unfold ordered at ord
    rw [if_pos (show p.val ≤ 35 by omega)] at ord
    omega
  have ne : xs≠[] := by intro q;rw [q,List.length_nil] at len;omega
  have last := List.getLast?_eq_some_getLast ne
  obtain ⟨L⟩ := lineup p act (span_le _) (by omega) rfl (by rw [List.length_map];omega)
  have z := summedPanels L rfl v last act (span_le _) short (by omega)
  rw [netMass,quoteMass,last,panelPrice]
  simp only [z,rates,Reentry.Uniform2754.HighSource.sizeFactor,if_neg (show ¬11≤xs.length by omega),one_mul]
#print axioms massPanel
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
