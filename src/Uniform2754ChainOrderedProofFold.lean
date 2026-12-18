import Uniform2754ChainOrderedProofReindex
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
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
variable {I : Type} [DecidableEq I]

def choices (V : Finset I) (r : I → ℚ) (f : ℕ → ℚ) (k : ℕ) :=
  ∑ T ∈ V.powerset,(∏ i ∈ T,r i)*f (k+T.card)

theorem choicesInsert (V : Finset I) (r : I → ℚ) (f : ℕ → ℚ) (k : ℕ)
    {i : I} (hi : i ∉ V) :
    choices (insert i V) r f k = choices V r f k + r i*choices V r f (k+1) := by
  unfold choices
  rw [powerset_insert, sum_union]
  · rw [sum_image, mul_sum]
    · congr 1
      apply sum_congr rfl
      intro T ht
      have ne : i ∉ T := fun m => hi ((mem_powerset.mp ht) m)
      rw [prod_insert ne,card_insert_of_notMem ne,mul_assoc,Nat.add_right_comm k 1,Nat.add_assoc]
    intro U hu T ht same
    have a : i ∉ U := fun t => hi ((mem_powerset.mp hu) t)
    have b : i ∉ T := fun t => hi ((mem_powerset.mp ht) t)
    simpa [a,b] using congrArg (fun S : Finset I => S.erase i) same
  rw [disjoint_left]
  intro S hS h
  obtain ⟨U,_,rfl⟩ := mem_image.mp h
  exact hi ((mem_powerset.mp hS) (mem_insert_self _ _))

def coverage (p : Fin 44) (g : List Tile) (a t : ℕ) :=
  choices univ (fee p g) (table8 a) t

theorem foldedPanel (S live : Finset (Fin n)) (s : Status) (W : Fin n → Rates) :
    panel p g S live s W =
      choices (spares S live s) (renewal W) (coverage p g (centerCount S live s)) 0 := by
  unfold panel choices coverage
  dsimp only
  let V := spares S live s
  let a := centerCount S live s
  let f := fun B : Finset (Fin g.length) => ∏ i ∈ B,fee p g i
  have eq (b : ℕ) :
      (∑ u ∈ range (V.card+1), ((b+u).descFactorial b:ℚ) *
        orderedCost V (renewal W) u * normalized a (b+u)) =
      ∑ T ∈ V.powerset, (∏ i ∈ T,renewal W i)*table8 a (b+T.card) := by
    rw [sum_powerset V (fun T => (∏ i ∈ T,renewal W i)*table8 a (b+T.card))]
    simp_rw [reuseCount]
  unfold choices
  simp_rw [show spares S live s=V from rfl,show centerCount S live s=a from rfl,eq,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun T _ => sum_congr rfl fun B _ => ?_
  rw [Nat.zero_add,Nat.add_comm T.card]
  ring

theorem optionChoices (V : Finset (Fin n)) (W : Fin n → Rates) (f : ℕ → ℚ) (k : ℕ) :
    choices (V.map asOption) (renewal W) f k =
    choices V (fun i => (W i).fresh) f k := by
  induction V using Finset.induction_on generalizing k with
  | empty => simp [choices]
  | @insert a V ha ih =>
    rw [map_insert,choicesInsert _ _ _ _ (by simpa using ha),choicesInsert V _ _ _ ha,ih,ih]
    rfl

theorem spareShape (S live : Finset (Fin n)) (s : Status) :
    spares S live s = if s.live then (Sᶜ \ live).map asOption else insert none ((Sᶜ \ live).map asOption) := by
  ext i
  cases i <;> cases h : s.live <;> simp [spares,h,asOption]

theorem coreSize (S live : Finset (Fin n)) (s : Status) (hl : live ⊆ Sᶜ) :
    centerCount S live s = live.card+(if s.live then 1 else 0) := by
  have eq : (univ.filter fun i : Option (Fin n) => i.elim (s.live=true) (fun a => a ∉ S ∧ a ∈ live)) =
      if s.live then insert none (live.map asOption) else live.map asOption := by
    ext i
    cases i with
    | none => cases h : s.live <;> simp [h,asOption]
    | some a =>
      have allow : a ∈ live → a ∉ S := fun u => mem_compl.mp (hl u)
      cases h : s.live <;> simp [h,asOption, and_iff_right_of_imp allow]
  unfold centerCount
  rw [eq]
  split
  · rw [card_insert_of_notMem (by simp [asOption]),card_map]
  rw [card_map,Nat.add_zero]

def carrierEnd (p : Fin 44) (g : List Tile) (a u : ℕ) :=
  let D := (2:ℚ)^(36-(p.val+1))
  (coverage p g (a+1) u+(D-1)*(coverage p g a u+(1/2^8)*coverage p g a (u+1))) / D

theorem pairedPanel (S live : Finset (Fin n)) (hl : live ⊆ Sᶜ) (W : Fin n → Rates) :
    (panel p g S live .centered W + ((2:ℚ)^(36-(p.val+1))-1)*panel p g S live .pending W) /
       2^(36-(p.val+1)) =
     choices (Sᶜ \ live) (fun i => (W i).fresh) (carrierEnd p g live.card) 0 := by
  rw [foldedPanel,foldedPanel,coreSize _ _ _ hl,coreSize _ _ _ hl,spareShape,spareShape]
  simp only [Status.live,if_true,Bool.false_eq_true,if_false,Nat.add_zero]
  rw [choicesInsert _ _ _ _ (by simp [asOption]),optionChoices,optionChoices,optionChoices]
  simp only [choices,show renewal W none=1/2^8 from rfl, mul_sum,←sum_add_distrib,sum_div]
  apply sum_congr rfl
  intro T _
  rw [Nat.zero_add,Nat.add_comm 1 T.card]
  unfold carrierEnd
  ring
#print axioms pairedPanel

def weightAt (W : I → Rates) (L : Finset I) (i : I) :=
  if i ∈ L then (W i).joins else (W i).away

def tally (V : Finset I) (W : I → Rates) (f : ℕ → ℕ → ℚ) (c r : ℕ) :=
  ∑ L ∈ V.powerset,(∏ i ∈ V,weightAt W L i) *
    choices (V \ L) (fun i => (W i).fresh) (f (c+L.card)) r

theorem tallyInsert (V : Finset I) (W : I → Rates) (f : ℕ → ℕ → ℚ) (c r : ℕ)
    {i : I} (hi : i ∉ V) :
    tally (insert i V) W f c r =
      (W i).away*(tally V W f c r + (W i).fresh*tally V W f c (r+1)) +
      (W i).joins*tally V W f (c+1) r := by
  unfold tally
  have notin {T : Finset I} (h : T ∈ V.powerset) : i ∉ T := fun q => hi (mem_powerset.mp h q)
  rw [powerset_insert,sum_union,sum_image]
  · simp only [mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro T ht
    have ne := notin ht
    have off : insert i V \ T=insert i (V \ T) := by ext a;by_cases h : a=i <;> simp [h,ne]
    have on : insert i V \ insert i T=V \ T := by ext a;by_cases h : a=i <;> simp [h,hi]
    have eq : (∏ j ∈ V,weightAt W (insert i T) j) = ∏ j ∈ V,weightAt W T j := by
      apply prod_congr rfl
      intro j hj
      have h : j ≠ i := by rintro rfl;contradiction
      simp [weightAt,h]
    rw [off,on,prod_insert hi,prod_insert hi,eq,card_insert_of_notMem ne,
      choicesInsert _ _ _ _ (show i ∉ V \ T from fun q => hi (mem_sdiff.mp q).1)]
    rw [show weightAt W T i=(W i).away from if_neg ne,
      show weightAt W (insert i T) i=(W i).joins from if_pos (mem_insert_self _ _),
      show c+(T.card+1)=c+1+T.card by omega]
    ring
  · intro U hu T ht same
    simpa [notin hu,notin ht] using congrArg (fun S : Finset I => S.erase i) same
  rw [disjoint_left]
  intro S hS h
  obtain ⟨U,_,rfl⟩ := mem_image.mp h
  exact notin hS (mem_insert_self _ _)
#print axioms tallyInsert

theorem panelTally (S : Finset (Fin n)) (W : Fin n → Rates) :
    (∑ live ∈ Sᶜ.powerset,localPanel p g W S live) =
      2^(p.val+1+generation g-36)*tally Sᶜ W (carrierEnd p g) 0 0 := by
  rw [tally,mul_sum]
  apply sum_congr rfl
  intro L hL
  have all : (∏ i,channel W S L i) = ∏ i ∈ Sᶜ,weightAt W L i := by
    have eq : ∀ a ∈ S, channel W S L a=1 := fun a ha => if_pos ha
    rw [←prod_mul_prod_compl S,prod_eq_one eq,one_mul]
    exact prod_congr rfl fun i hi => if_neg (mem_compl.mp hi)
  rw [Nat.zero_add,←pairedPanel _ _ (mem_powerset.mp hL),localPanel,all]
  ring
#print axioms panelTally

def family (V A : Finset I) (W : I → Rates) (f : ℕ → ℕ → ℚ) (d c r : ℕ) :=
  ∑ S ∈ (V ∩ A).powersetCard d,(∏ a ∈ S,(W a).selected)*tally (V \ S) W f c r

def passLabel (V A : Finset I) (W : I → Rates) (f : ℕ → ℕ → ℚ) (d c r : ℕ) (i : I) :=
  (W i).away * (family V A W f d c r + (W i).fresh*family V A W f d c (r+1)) +
  (W i).joins * family V A W f d (c+1) r

theorem passing (V A : Finset I) (W : I → Rates) (f : ℕ → ℕ → ℚ) (d c r : ℕ)
    {i : I} (hi : i ∉ V) :
    (∑ S ∈ (V ∩ A).powersetCard d,(∏ a ∈ S,(W a).selected)*tally (insert i V \ S) W f c r)
     = passLabel V A W f d c r i := by
  unfold passLabel family
  simp only [mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro T ht
  have ne : i ∉ T := fun q => hi (mem_inter.mp ((mem_powersetCard.mp ht).1 q)).1
  have off : insert i V \ T=insert i (V \ T) := by ext a;by_cases h : a=i <;> simp [h,ne]
  rw [off,tallyInsert _ _ _ _ _ (show i ∉ V \ T from fun q => hi (mem_sdiff.mp q).1)]
  ring

theorem familySucc (V A : Finset I) (W : I → Rates) (f : ℕ → ℕ → ℚ) (d c r : ℕ)
    {i : I} (hi : i ∉ V) :
    family (insert i V) A W f (d+1) c r = passLabel V A W f (d+1) c r i +
     (if i ∈ A then (W i).selected*family V A W f d c r else 0) := by
  by_cases mem : i ∈ A
  · have on : insert i V ∩ A=insert i (V ∩ A) := by ext a;by_cases h : a=i <;> simp [h,mem]
    have absent : i ∉ V ∩ A := fun q => hi (mem_inter.mp q).1
    have notin {T : Finset I} (h : T ∈ (V ∩ A).powersetCard d) :
        i ∉ T := fun q => absent ((mem_powersetCard.mp h).1 q)
    rw [family,on,powersetCard_succ_insert absent,sum_union,sum_image,
      passing V A W f (d+1) c r hi,if_pos mem,family,mul_sum]
    · congr 1
      apply sum_congr rfl
      intro T ht
      have eq : insert i V \ insert i T=V \ T := by ext a;by_cases h : a=i <;> simp [h,hi]
      rw [eq,prod_insert (notin ht),mul_assoc]
    · intro U hu T ht same
      simpa [notin hu,notin ht] using congrArg (fun S : Finset I => S.erase i) same
    rw [disjoint_left]
    intro S hS h
    obtain ⟨U,_,rfl⟩ := mem_image.mp h
    exact absent ((mem_powersetCard.mp hS).1 (mem_insert_self _ _))
  have off : insert i V ∩ A=V ∩ A := by ext a;by_cases h : a=i <;> simp [h,mem]
  rw [family,off,if_neg mem,add_zero,passing V A W f (d+1) c r hi]

theorem familyZero (V A : Finset I) (W : I → Rates) (f : ℕ → ℕ → ℚ) (c r : ℕ)
    {i : I} (hi : i ∉ V) :
    family (insert i V) A W f 0 c r = passLabel V A W f 0 c r i := by
  rw [←passing V A W f 0 c r hi]
  simp [family]
#print axioms familySucc

def generationFactor (p : Fin 44) (g : List Tile) : ℚ :=
  if p=35 ∧ 0 < generation g then 2^(p.val+1+generation g-36)/2 else 2^(p.val+1+generation g-36)

theorem linearized (A : Finset (Fin n)) (W : Fin n → Rates) (p : Fin 44) (m : Fin 9) :
    templateSum p m A W =
      ∑ g ∈ templates (span p.val) (m.val+3),
        ((m.val+3).factorial:ℚ)*generationFactor p g*family univ A W (carrierEnd p g) (m.val+3) 0 0 := by
  unfold templateSum
  dsimp only
  apply sum_congr rfl
  intro g _
  rw [family,univ_inter,mul_sum]
  apply sum_congr rfl
  intro S _
  rw [panelPrice]
  rw [panelTally,show univ \ S = Sᶜ by rfl]
  unfold generationFactor
  split <;> ring

theorem familyEmpty (A : Finset I) (W : I → Rates) (f : ℕ → ℕ → ℚ) (d c r : ℕ) :
    family ∅ A W f d c r=if d=0 then f c r else 0 := by
  cases d with
  | zero => simp [family,tally,choices]
  | succ d =>
    have e : (∅ : Finset I).powersetCard (d+1) = ∅ := powersetCard_eq_empty.mpr (by simp)
    simp [family,e]
#print axioms linearized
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
variable {I : Type} [DecidableEq I]

abbrev Matrix3 := ℕ → ℕ → ℕ → ℚ
def addEntry (a : Rates) (M : Matrix3) (d c r : ℕ) :=
  a.away*(M d c r+a.fresh*M d c (r+1)) + a.joins*M d (c+1) r +
  if d=0 then 0 else a.selected*M (d-1) c r

instance : LeftCommutative addEntry where
  left_comm a b M := by
    funext d c r
    cases d with
    | zero => simp only [addEntry,if_true];ring
    | succ d =>
      cases d with
      | zero => simp only [addEntry,Nat.succ_ne_zero,if_false,Nat.succ_sub_one,if_true];ring
      | succ d => simp only [addEntry,Nat.succ_ne_zero,if_false,Nat.succ_sub_one];ring

def inventory (V A : Finset I) (W : I → Rates) : Multiset Rates :=
  V.val.map fun i => { W i with selected := if i ∈ A then (W i).selected else 0 }

def evaluate (B : Multiset Rates) (f : ℕ → ℕ → ℚ) :=
  B.foldr addEntry (fun d c r => if d=0 then f c r else 0)

theorem compiled (V A : Finset I) (W : I → Rates) (f : ℕ → ℕ → ℚ) :
    family V A W f = evaluate (inventory V A W) f := by
  induction V using Finset.induction_on with
  | empty =>
    funext d c r
    rw [familyEmpty]
    simp [evaluate,inventory]
  | @insert i V hi ih =>
    have eq : inventory (insert i V) A W =
        { W i with selected := if i ∈ A then (W i).selected else 0 } ::ₘ inventory V A W := by
      unfold inventory
      rw [Finset.insert_val_of_notMem hi,Multiset.map_cons]
    rw [eq,evaluate,Multiset.foldr_cons,←show evaluate (inventory V A W) f =
      (inventory V A W).foldr addEntry (fun d c r => if d=0 then f c r else 0) from rfl,←ih]
    funext d c r
    cases d with
    | zero => rw [familyZero V A W f c r hi];simp [passLabel,addEntry]
    | succ d =>
      rw [familySucc V A W f d c r hi]
      by_cases e : i ∈ A <;> simp [addEntry,passLabel,e]

def basket (p : Fin 44) (m : Fin 9) (B : Multiset Rates) :=
  ∑ g ∈ templates (span p.val) (m.val+3),
    ((m.val+3).factorial:ℚ)*generationFactor p g*evaluate B (carrierEnd p g) (m.val+3) 0 0

theorem compiledBill (A : Finset (Fin n)) (W : Fin n → Rates) (p : Fin 44) (m : Fin 9) :
    templateSum p m A W = basket p m (inventory univ A W) := by
  rw [linearized,basket]
  simp_rw [compiled]
#print axioms compiledBill

def cohort (p : Fin 44) (m : Fin 9) (v : Population k n p.val x) :=
  inventory univ (active v 36 (m.val+3)) (rates v)

def orderedAggregate (p : Fin 44) (m : Fin 9) (k : Fin 3) (hn : 0<n) (x : Ticket) :=
  ∑ H ∈ regions k hn p.isLt x, let v := representative k hn p.isLt x H; probability (Reentry.Uniform2754.HighSource.history v.H) * basket p m (cohort p m v)

def totalOrdered (p : Fin 44) (k : Fin 3) (i : Fin 28) :=
  ∑ m : Fin 9, if ordered p m then scale k i *
    (Load.unitCap k * avg (orderedAggregate p m k (Nat.succ_pos i.val))) else 0

theorem directOrdered (k : Fin 3) (i : Fin 28) (lo : 32 ≤ p.val) (hi : p.val < 36) :
    direct p k i ≤ totalOrdered p k i := by
  apply le_trans (invoiceEarly k i lo hi)
  unfold totalAggregate totalOrdered aggregate orderedAggregate cohort
  simp_rw [compiledBill]
  <;> exact le_rfl
#print axioms directOrdered
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
