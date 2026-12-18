import Uniform2754ChainOrderedProofAirtime
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial Reentry.Paired
variable {p : Fin 44} {d : ℕ} {S : Finset Ticket}

namespace Fourth
open Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Coins Coins.Forty PhysicalRanks Paired

variable {X : Type}

namespace Batch40
variable (D : Batch40 n X) (w : Path)


variable {g : ℕ} {H : Ticket → Prop}
def startPrice (p : Fin 44) (g : ℕ) := (2:ℚ)^(min 44 (p.val+1+g)-40)/2^(40-(p.val+1+g))

def carryPrice (p : Fin 44) (g : ℕ) := startPrice p g * 2^(p.val+1+g-44)

theorem carryEq (p : Fin 44) (g : ℕ) (hi : p.val<40) :
    carryPrice p g= (2:ℚ)^g * (1/2^(40-(p.val+1))) := by
  unfold carryPrice startPrice
  rw [div_mul_eq_mul_div,←pow_add,mul_one_div]
  rw [div_eq_div_iff (by positivity) (by positivity),←pow_add,←pow_add]
  congr 1;omega

theorem carryFirst (lo : 36≤p.val) (hi : p.val<40) (free : Exposed k (p.val+1+g) H)
    (U : Finset Ticket) (sub : U⊆batchOf H)
    (center : ∀ a∈U,(carry k x p g a).site 40=(Event.path k x).site 40) :
    Sparse (carry k x p g) blank U 40 (((batchOf H).card:ℚ)*startPrice p g) := by
  have sp := sparseCarry (x:=x) free
  by_cases old : p.val+1+g≤40
  · unfold startPrice
    rw [min_eq_right (by omega),Nat.sub_eq_zero_of_le old,pow_zero]
    refine fixedLater sp sub old (by decide) (by omega) ?_
      (fun a ha b hb => (center a ha).trans (center b hb).symm)
    intro a _ b _
    have site (y : Ticket) : (firstFrame k x p.val).atSite g
        ((carry k x p g y).site (p.val+1+g)) (Geometry.size g - Bool.toNat false) :=
      walking (j:=p.val) (k:=k) (x:=x) (Event.path k y) false
        (!((firstFrame k x p.val).turnBit (Event.turn y (p.val+1+g)))) (le_refl g)
    exact samePoint (site a) (site b)
  intro T s same
  have start := sp T (s.trans sub) (fun a ha b hb =>
    ⟨rfl,fun t l u => (same _ ha _ hb).2 _ (by omega) u⟩)
  unfold startPrice
  rw [show 40-(p.val+1+g)=0 by omega,pow_zero,div_one,
      show 44-40=(44-(p.val+1+g))+(min 44 (p.val+1+g)-40) by omega,pow_add,←mul_assoc]
  exact mul_le_mul_of_nonneg_right start (by positivity)

theorem shadowRun (lo : 36≤p.val) (hi : p.val<40) (free : Exposed k (p.val+1+g) H)
    (r : Run) (h : r.valid) (ne : r≠.dark) :
    (((batchOf H).filter fun a => Models (carry k x p g a) (Event.path k x) 40 r).card:ℚ) ≤
       ((batchOf H).card:ℚ)*(if (r.atSlot 0).central then startPrice p g else 0) * directMass r 1 := by
  let T := (batchOf H).filter fun a => Models (carry k x p g a) (Event.path k x) 40 r
  rcases T.eq_empty_or_nonempty with empty|⟨a,ha⟩
  · change (T.card:ℚ) ≤ _
    rw [empty,card_empty,Nat.cast_zero]
    unfold directMass startPrice
    split <;> positivity
  have mod (y : Ticket) (hy : y∈T) := (mem_filter.mp hy).2
  have no : r.toll≠1 := by
    intro fee
    obtain ⟨_,u,m⟩ := Run.span h ne
    have st : (firstFrame k x p.val).atSite 0 ((carry k x p g a).site (p.val+1)) 1 := by
      rw [shadowStart];exact anchor k x p.val
    exact noLater (t:=40+r.first) lo hi st (.inl ⟨by omega,by omega,arrival (mod _ ha) fee⟩)
  have off : r.first=0 ∧ (r.atSlot 0).central=true := by
    cases r <;> simp [Run.toll,Run.first,Run.atSlot,Reentry.Event.central] at ne no ⊢
    split_ifs <;> first | rfl | omega
  rw [if_pos off.2]
  refine fly mod ne h ?_
  rw [off.1,Nat.add_zero]
  refine carryFirst lo hi free T (filter_subset _ _) fun y hy => ?_
  exact (Reentry.sameCenter _ _ 40 0).mp (by rw [(mod y hy).2 0 (by decide)];exact off.2)
#print axioms shadowRun


def avoid (k : Fin 3) (x : Ticket) (p : Fin 44) (g : ℕ) (H : Ticket → Prop) :=
  (batchOf H).filter fun y => (carry k x p g y).site 40≠(Event.path k x).site 40

theorem zeroAway (hi : p.val<40) (free : Exposed k (p.val+1) H) :
    ((avoid k x p 0 H).card:ℚ) ≤ ((batchOf H).card:ℚ) * (1-1/2^(40-(p.val+1))) := by
  let d := 40-(p.val+1)
  let t := p.val+1
  let B := batchOf H
  let w := Event.path k x
  let S := B.filter (fun z => (carry k x p 0 z).site 40=w.site 40)
  let c : Bits d := fun i => if i.val=0 then !(w.dir (t+i.val)) else w.dir (t+i.val)
  have ht : t+d=40 := by unfold t d;omega
  have inj := (involBits (show t+d ≤ 46 by omega)).injective
  have sub : B.card ≤ (S ×ˢ (univ : Finset (Bits d))).card := by
    apply card_le_card_of_injOn (fun z => spliceBits t (z,c))
    · intro z hz
      have h : H z := (takeTicket _ _).mp hz
      refine mem_product.mpr ⟨mem_filter.mpr ⟨(takeTicket _ _).mpr
        (free t le_rfl d z c h),?_⟩,mem_univ _⟩
      let y := Wide.replace z t c
      have same : read (carry k x p 0 y) t d=read w t d := by
        funext i
        have get : Event.turn y (t+i.val)=c i := congrFun (Wide.extract k z t c (by omega)) i
        rw [read,read,carryDir _ _ _ _ _ (by unfold t;omega),get]
        unfold c
        by_cases eq : i.val=0
        · rw [if_pos eq,if_pos (by unfold t;omega),Bool.not_not]
        rw [if_neg eq,if_neg (by unfold t;omega)]
      change (carry k x p 0 y).site 40=w.site 40
      rw [←ht,Fin.ext_iff,position _ t d,position w t d,same]
      rw [show (carry k x p 0 y).site t=w.site t from shadowStart _]
    exact fun _ _ _ _ eq => congrArg Prod.fst (inj eq)
  rw [card_product,card_univ,bitCount] at sub
  have sc : (B.card:ℚ)*(1/2^d) ≤ S.card := by
    rw [mul_one_div,div_le_iff₀ (by positivity)]
    exact_mod_cast sub
  have card : (avoid k x p 0 H).card + S.card = B.card := by
    rw [add_comm]
    exact card_filter_add_card_filter_not _
  have card' : ((avoid k x p 0 H).card:ℚ) + S.card = B.card := by exact_mod_cast card
  change _ ≤ (B.card:ℚ)*(1-1/2^d)
  rw [mul_sub,mul_one];linarith

def offFee (p : Fin 44) (g : ℕ) :=
  if p.val+1=40 then (0:ℚ) else if g=0 then 1-1/2^(40-(p.val+1)) else 1

theorem shadowOff (hi : p.val<40) (free : Exposed k (p.val+1+g) H) :
    ((avoid k x p g H).card:ℚ) ≤ ((batchOf H).card:ℚ) * offFee p g := by
  unfold offFee
  split
  next endt =>
    have z : avoid k x p g H = ∅ := by
      apply eq_empty_of_forall_notMem
      intro a m
      apply (mem_filter.mp m).2
      rw [←endt]
      exact shadowStart _
    rw [z,card_empty,Nat.cast_zero,mul_zero]
  split
  next e => subst g; exact zeroAway hi free
  rw [mul_one]
  exact Nat.cast_le.mpr (card_filter_le ..)
#print axioms shadowOff


theorem refreshStable (w : Ticket) (c : Col) :
    same44 (carry k x p g (finishColumn k w c)) (carry k x p g w) := by
  have turn (i : ℕ) (hi : i<44) :
      (carry k x p g (finishColumn k w c)).dir i=(carry k x p g w).dir i := by
    by_cases h : p.val+1+g ≤ i
    · rw [carryDir _ _ _ _ _ h,carryDir _ _ _ _ _ h,
        show Event.turn (finishColumn k w c) i=Event.turn w i from Ordered.paintTurn k w _ c hi]
    simp [carry,walk,travel,show i<p.val+1+g by omega]
  refine ⟨?_,turn⟩
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Path.follows,Path.follows,ih (by omega),turn _ hi]

def carryRate (p : Fin 44) (g : ℕ) (b : Option Bool) :=
  match b with
  | none => offFee p g
  | some t => if t then carryPrice p g else 0

theorem shadowTail (lo : 36≤p.val) (hi : p.val<40) (free : Exposed k (p.val+1+g) H)
    (limit : p.val+1+g≤45) (closed : closedAt k (p.val+1+g) (batchOf H))
    (r : Run) (h : r.valid) (ne : r≠.dark) (y : Site × Col) :
    ((((batchOf H).filter fun a => Models (carry k x p g a) (Event.path k x) 40 r).filter
      (fun a => carriedTag k x p g a=y)).card:ℚ) ≤
      ((batchOf H).card:ℚ)*carryRate p g (some (r.atSlot 0).central) * directMass r 1/Fintype.card Col := by
  let T := (batchOf H).filter fun a => Models (carry k x p g a) (Event.path k x) 40 r
  have stable : closedAt k (p.val+1+g) T := by
    intro a ha c hd
    refine mem_filter.mpr ⟨closed _ (mem_filter.mp ha).1 c hd,?_⟩
    exact (same44.models (le_refl 40) (refreshStable a c) ⟨fun _ _ => rfl,fun _ _ => rfl⟩).mpr (mem_filter.mp ha).2
  refine le_trans (inspectColumn _ (rankSeparation k x p g limit) stable (filter_subset _ _) ?_)
    (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
  · intro a ha z hz
    exact congrArg Prod.snd ((mem_filter.mp ha).2.trans (mem_filter.mp hz).2.symm)
  refine (mul_le_mul_of_nonneg_right (shadowRun lo hi free r h ne) (by positivity)).trans (le_of_eq ?_)
  cases z : (r.atSlot 0).central <;> simp [carryRate,carryPrice,z] <;> ring


theorem shadowNN (p : Fin 44) (g : ℕ) (s : Option Bool) : 0 ≤ carryRate p g s := by
  cases s with
  | none =>
    unfold carryRate offFee
    split_ifs
    · exact le_rfl
    · exact sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num : (0:ℚ)<1)
        (one_le_pow₀ (by norm_num : (1:ℚ)≤2)) |>.trans_eq (by norm_num))
    · norm_num
  | some s =>
    simp only [carryRate,carryPrice,startPrice]
    split <;> positivity

theorem shadow (lo : 36≤p.val) (hi : p.val<40) (free : Exposed k (p.val+1+g) H)
    (limit : p.val+1+g≤45) (closed : closedAt k (p.val+1+g) (batchOf H))
    (D : Batch40 n Ticket) (q : Fin n)
    (u : D.U q=batchOf H) (path : D.path q=carry k x p g) (col : D.color q=carriedColumn k x p g)
    (fee : ∀ z,D.cash q z=((batchOf H).card:ℚ)*carryRate p g z) :
    D.Price (Event.path k x) q := by
  constructor
  · intro z
    rw [fee]
    exact mul_nonneg (Nat.cast_nonneg _) (shadowNN _ _ _)
  · rw [absent,u,path,fee]
    exact shadowOff hi free
  · intro r h ne
    rw [flight,u,path,linePrice,fee]
    refine (shadowRun lo hi free r h ne).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) (by unfold directMass;positivity))
    simp only [carryRate,carryPrice]
    split
    · exact le_mul_of_one_le_right (by unfold startPrice;positivity) (one_le_pow₀ (by norm_num))
    exact le_rfl
  · intro e hs
    simp only [absent,u,path,col,fee,carryRate,Bool.false_eq_true,if_false,mul_zero]
    apply le_of_eq
    rw [Nat.cast_eq_zero,card_eq_zero]
    apply eq_empty_of_forall_notMem
    intro a ha
    have hit := (mem_filter.mp ha).2
    have last : e.1≤45 := by
      obtain ⟨d,_,j,hj,_,_,_,rfl⟩ := hs
      simp only [Reentry.Partial.letter];omega
    have z : (carry k x p g a).site e.1=e.2 := by
      unfold extendedSite at hit
      split at hit
      · exact hit
      rename_i no
      rw [show e.1=44+1 by omega,Path.follows]
      exact hit
    have st : (firstFrame k x p.val).atSite 0 ((carry k x p g a).site (p.val+1)) 1 := by
      rw [shadowStart];exact anchor k x p.val
    exact noLater (t:=e.1) lo hi st (.inr (by rw [z];exact hs))
  · intro r h ne y _
    simp only [flight,tag,u,path,col,linePrice,fee]
    exact shadowTail lo hi free limit closed r h ne y
  · intro y ok
    simp only [absent,tag,u,path,col,fee,carryRate,Bool.false_eq_true,if_false,mul_zero,zero_div]
    apply le_of_eq
    rw [Nat.cast_eq_zero,card_eq_zero]
    apply eq_empty_of_forall_notMem
    intro a ha
    have live : (carry k x p g a).site 44 ∈ PhysicalRanks.regions ((Event.path k x).site 44) := by
      rw [show (carry k x p g a).site 44=y.1 from congrArg Prod.fst (mem_filter.mp ha).2]
      exact ok
    exact (mem_filter.mp (mem_filter.mp ha).1).2
      (through40 (t:=p.val+1) (by omega) hi (shadowStart a)
        (closeOuter (shadowStart a) (by omega) (by omega) live))
#print axioms shadow

end Batch40
end Fourth
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial Reentry.Paired
variable {p : Fin 44} {d : ℕ} {S : Finset Ticket}

namespace Fourth
open Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Coins Coins.Forty PhysicalRanks Paired

variable {X : Type}

namespace Batch40
variable (D : Batch40 n X) (w : Path)


local notation "Pop" => Reentry.Uniform2754.HighSource.LateCount.Full.Population
variable {m : ℕ}

def activePrice (v : Pop k n p.val x) (xs : List (Cover.Mark (Fin n))) (i : Fin n) :=
  if i∈owners xs then carryRate p (heads xs i).i else plainRate v i

def teamPath (k : Fin 3) (x : Ticket) (p : Fin 44) (xs : List (Cover.Mark (Fin n))) (i : Fin n) :=
  if i∈owners xs then carry k x p (heads xs i).i else Event.path k

def teamColor (k : Fin 3) (x : Ticket) (p : Fin 44) (xs : List (Cover.Mark (Fin n))) (i : Fin n) :=
  if i∈owners xs then carriedColumn k x p (heads xs i).i else columnAt k

def actual (v : Pop k n p.val x) (xs : List (Cover.Mark (Fin n))) (f : Fin m ↪ Fin n) :
    Batch40 m Ticket :=
  ⟨populationBatch v xs ∘ f,teamPath k x p xs ∘ f,teamColor k x p xs ∘ f,
    fun i z => ((populationBatch v xs (f i)).card:ℚ)*activePrice (p:=p) v xs (f i) z⟩

theorem actualAgree (v : Pop k n p.val x) (xs : List (Cover.Mark (Fin n))) (f : Fin m ↪ Fin n)
    (i : Fin m) (a : Ticket) :
    ((actual (p:=p) v xs f).color i a).1=((actual (p:=p) v xs f).path i a).dir 44 := by
  simp only [actual,Function.comp_apply,teamColor,teamPath]
  split <;> rfl

theorem actualSound (v : Pop k n p.val x) (e : realization k x p.val (span p.val) b xs)
    (lo : 36≤p.val) (hi : p.val<40) {b' : Bucket n} (gen : generated v b')
    (f : Fin m ↪ Fin n) :
    (actual (p:=p) v xs f).Sound (Event.path k x) := by
  apply ready
  intro i
  by_cases z : f i ∈ owners xs
  · have mz := (headSpec (f i) z).1
    have top := (Cover.Band.Trail.after _ e _ mz).1.1
    change (heads xs (f i)).i < min 11 (45-p.val) at top
    have bound (a : Cover.Mark (Fin n)) (h : a∈xs) (j : a.key=f i) :
        p.val+1+a.i ≤ p.val+1+(heads xs (f i)).i := by
      have small : a.i < min 11 (45-p.val) := (Cover.Band.Trail.after _ e _ h).1.1
      rcases atMostTwo e (span_le _) (f i) z a h j with ha|⟨_,l,_⟩
      · rw [ha]
      omega
    refine shadow lo hi ?_ (by omega : p.val+1+(heads xs (f i)).i≤45)
      (markedClosed v gen e _ bound) _ i rfl ?_ ?_ ?_
    · exact markedFree v e (by unfold span;omega) _ _ (fun a h j => by have := bound a h j;omega)
    · simp only [actual,Function.comp_apply,teamPath,if_pos z]
    · simp only [actual,Function.comp_apply,teamColor,if_pos z]
    intro s
    simp only [actual,populationBatch,activePrice,if_pos z]
  have unmarkedEq : marked v xs (f i)=v.H (f i) := by
    funext t
    exact propext ⟨And.left,fun q => ⟨q,fun a h eq => False.elim (z (eq ▸ owns h))⟩⟩
  refine unmarked v (f i) lo hi gen _ i ?_ ?_ ?_ ?_
  · simp only [actual,populationBatch,Function.comp_apply,unmarkedEq]
  · simp only [actual,Function.comp_apply,teamPath,if_neg z]
  · simp only [actual,Function.comp_apply,teamColor,if_neg z]
  intro s
  simp only [actual,populationBatch,unmarkedEq,activePrice,if_neg z]
#print axioms actualSound


theorem subsetBill (f : Fin m ↪ Fin n) (U : Fin n → Finset Ticket) (F : Bucket m → ℚ)
    (nn : ∀ x,0 ≤ F x) :
    (∑ x ∈ Fintype.piFinset U, F (x ∘ f)) ≤
      (∏ i∈(univ.map f)ᶜ,((U i).card:ℚ)) * ∑ y ∈ Fintype.piFinset (U ∘ f), F y := by
  have on (x : Bucket n) (hx : x∈Fintype.piFinset U) : x ∘ f ∈ Fintype.piFinset (U ∘ f) :=
    Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mp hx (f i)
  rw [←sum_fiberwise_of_maps_to on,mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [sum_congr rfl (fun x hx => congrArg F (mem_filter.mp hx).2),sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (nn _)
  let J := (univ.map f)ᶜ
  let B := fun i : ↥J => U i.val
  have inj : ((Fintype.piFinset U).filter (fun x => x ∘ f = y)).card ≤
      (Fintype.piFinset B).card := by
    apply card_le_card_of_injOn (fun x (j : ↥J) => x j.val)
    · intro x hx
      exact Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mp (mem_filter.mp hx).1 i.val
    intro x hx z hz eq
    funext i
    by_cases used : i ∈ univ.map f
    · obtain ⟨j,_,rfl⟩ := mem_map.mp used
      exact congrFun ((mem_filter.mp hx).2.trans (mem_filter.mp hz).2.symm) j
    exact congrFun eq ⟨i,mem_compl.mpr used⟩
  rw [Fintype.card_piFinset] at inj
  rw [prod_subtype (univ.map f)ᶜ (fun _ => Iff.rfl)]
  exact_mod_cast inj

def getLabel (xs : List (Cover.Mark (Fin n))) (z : Cover.Mark (Fin n)) :=
  univ.filter (Fourth.allowed xs z)

def chosen (xs : List (Cover.Mark (Fin n))) (z : Cover.Mark (Fin n)) :
    Fin (getLabel xs z).card ↪ Fin n :=
  ((getLabel xs z).equivFin.symm.toEmbedding).trans (Function.Embedding.subtype _)

theorem represented (z : Cover.Mark (Fin n)) (i : Fin n) (h : Fourth.allowed xs z i) :
    ∃ j, chosen xs z j=i := by
  let a : ↥(getLabel xs z) := ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  exact ⟨(getLabel xs z).equivFin a,congrArg Subtype.val ((getLabel xs z).equivFin.symm_apply_apply a)⟩


theorem dueNN (T K : Finset (Fin m)) (h : K⊆T) :
    0 ≤ Forty.due K.card (T.card-K.card) := by
  have e := Forty.partialDue T K h
  rw [terminalFee,if_pos h] at e
  rw [←e,avg]
  refine div_nonneg (sum_nonneg fun v _ => sum_nonneg fun X _ => sum_nonneg fun r _ =>
    mul_nonneg (Coins.sharesNN ..) ?_) (Nat.cast_nonneg _)
  unfold Visits.endFare
  refine sum_nonneg fun _ _ => sum_nonneg fun _ _ => ?_
  refine mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_) (Nat.cast_nonneg _)
  unfold Visits.unitFee
  split
  · exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)
  exact le_rfl

def menu (f : Fin m ↪ Fin n) (W : Fin n → Option Bool → ℚ) :=
  ∑ T : Finset (Fin m), ∑ K∈T.powerset,
    (∏ i,W (f i) (if i∈T then some (decide (i∈K)) else none)) * Forty.due K.card (T.card-K.card)

theorem menuNN (v : Pop k n p.val x) (xs : List (Cover.Mark (Fin n))) (f : Fin m ↪ Fin n) :
    0 ≤ menu f (activePrice (p:=p) v xs) := by
  refine sum_nonneg fun T _ => sum_nonneg fun K h =>
    mul_nonneg (prod_nonneg fun i _ => ?_) (dueNN T K (mem_powerset.mp h))
  unfold activePrice
  split
  · exact shadowNN .. 
  exact ratePos ..

theorem factorCost (v : Pop k n p.val x) (xs : List (Cover.Mark (Fin n))) (f : Fin m ↪ Fin n) :
    (∏ i∈(univ.map f)ᶜ,((populationBatch v xs i).card:ℚ))*(actual (p:=p) v xs f).cost =
    (∏ i,((populationBatch v xs i).card:ℚ))*menu f (activePrice (p:=p) v xs) := by
  unfold cost menu
  simp only [mul_sum]
  refine sum_congr rfl fun T _ => sum_congr rfl fun K _ => ?_
  rw [←mul_assoc,←mul_assoc]
  congr 1
  have e : ∀ i, (actual (p:=p) v xs f).wage T K i =
      ((populationBatch v xs (f i)).card:ℚ)*activePrice (p:=p) v xs (f i)
         (if i∈T then some (decide (i∈K)) else none) := fun i => rfl
  rw [toll]
  simp only [e,prod_mul_distrib,←mul_assoc]
  congr 1
  have u := prod_mul_prod_compl (univ.map f) (fun i => ((populationBatch v xs i).card:ℚ))
  rw [mul_comm,←u,prod_map]


def slice (v : Pop k n p.val x) (xs : List (Cover.Mark (Fin n))) (z : Cover.Mark (Fin n)) :=
  menu (chosen xs z) (activePrice (p:=p) v xs)

def raw (u : Fin n → Finset Ticket) (k : Fin 3) (x : Ticket) :=
  ∑ a ∈ Fintype.piFinset u,terminalBatch k x a

theorem raw_le (v : Pop k n p.val x) (e : realization k x p.val (span p.val) b xs)
    (lo : 36≤p.val) (hi : p.val<40) {b' : Bucket n} (gen : generated v b')
    (z : Cover.Mark (Fin n)) (stop : xs.getLast?=some z) :
    raw (populationBatch v xs) k x ≤
      (∏ i,((populationBatch v xs i).card:ℚ))*slice (p:=p) v xs z := by
  let f := chosen xs z
  let D := actual (p:=p) v xs f
  let F := fun a => avg (fun R => avg (fun c => Masks.ind (D.result (Event.path k x) a R c)))
  have nn (a) : 0 ≤ F a := by
    unfold F avg Masks.ind
    refine div_nonneg (sum_nonneg fun _ _ => div_nonneg (sum_nonneg fun _ _ => ?_)
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    split <;> norm_num
  unfold slice
  rw [←factorCost]
  refine le_trans ?_ ((subsetBill f (populationBatch v xs) F nn).trans
    (mul_le_mul_of_nonneg_left (pooled (actualSound v e lo hi gen f) (actualAgree _ _ _))
      (prod_nonneg fun _ _ => Nat.cast_nonneg _)))
  apply sum_le_sum
  intro a ha
  have re := drawAvg f (fun R => avg (fun c => Masks.ind (D.result (Event.path k x) (a ∘ f) R c)))
  have id := drawAvg (Function.Embedding.refl _) (fun R => avg (fun c =>
    Masks.ind (D.result (Event.path k x) (a ∘ f) R c)))
  change terminalBatch k x a ≤ F (a ∘ f)
  refine le_trans ?_ (le_of_eq (re.trans id.symm))
  refine avgMono fun R => avgMono fun c => indicMono fun hit => ?_
  have u := transport v e lo hi stop a ha f (represented z) R c hit
  have A : shadowPath k x p xs a ∘ f=(fun i => D.path i ((a ∘ f) i)) := by
    funext i
    simp only [shadowPath,Function.comp_apply,D,actual,teamPath]
    split <;> rfl
  have B : shadowGuard k x p xs a ∘ f=(fun i => PhysicalRanks.decode i (D.tag i ((a ∘ f) i))) := by
    funext i
    simp only [shadowGuard,shadowPath,Function.comp_apply,D,actual,teamPath,teamColor,Batch40.tag]
    split <;> rfl
  rw [A,B] at u
  exact u
#print axioms raw_le

def costOf (v : Pop k n p.val x) (xs : List (Cover.Mark (Fin n))) :=
  match xs.getLast? with
  | none => 0
  | some z => Reentry.Uniform2754.HighSource.sizeFactor xs.length *
      (∏ i ∈ owners xs,v.unit i) * slice (p:=p) v xs z

theorem priced (v : Pop k n p.val x) {d : Fin 9} (hx : xs∈batches (p:=p) v d)
    (lo : 36≤p.val) (hi : p.val<40) {b' : Bucket n} (gen : generated v b') :
    raw (populationBatch v xs) k x / Fintype.card (Bucket n) ≤
      probability (Reentry.Uniform2754.HighSource.history v.H) * costOf (p:=p) v xs := by
  obtain ⟨len,b,real,e⟩ := batchSpec v hx
  have ne : xs≠[] := by intro q;rw [q,List.length_nil] at len;omega
  have stop := List.getLast?_eq_some_getLast ne
  refine le_trans (div_le_div_of_nonneg_right (raw_le v e lo hi gen _ stop) (Nat.cast_nonneg _)) ?_
  rw [mul_div_right_comm]
  change (∏ i,((batchOf (marked v xs i)).card:ℚ))/Fintype.card (Bucket n) * _ ≤ _
  rw [massFraction,costOf,stop]
  exact le_trans (mul_le_mul_of_nonneg_right (markedBound v (span_le _) (by unfold span;omega) real e)
    (menuNN (p:=p) v _ _)) (le_of_eq (by ring))
#print axioms priced


end Batch40
open Reentry.Uniform2754.HighSource.Return.OrbitBill
variable {y : Ticket}
theorem terminalNN (k : Fin 3) (x : Ticket) (b : Bucket n) : 0 ≤ terminalBatch k x b := by
  unfold terminalBatch avg Masks.ind
  refine div_nonneg (sum_nonneg fun _ _ => div_nonneg (sum_nonneg fun _ _ => ?_)
    (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  split <;> norm_num
theorem sumRegions (hn : 0<n) (q : SamePast k p.val x y) (same : Event.digits y=Event.digits x)
    (m : Fin 9) :
    (∑ b : Bucket n, runBill k p m y b) ≤
      ∑ H ∈ Reentry.Uniform2754.HighSource.LateCount.Full.regions k hn p.isLt x, let v := representative k hn p.isLt x H
        ∑ L ∈ batches (p:=p) v m, Batch40.raw (populationBatch v L) k y := by
  let f := fun (H : Region n) (L : List (Cover.Mark (Fin n))) (b : Bucket n) =>
    if b ∈ Fintype.piFinset (populationBatch (representative k hn p.isLt x H) L)
      then terminalBatch k y b else 0
  have nn (H L b) : 0 ≤ f H L b := by unfold f;split;exact terminalNN ..;exact le_rfl
  have eq (H : Region n) (L : List (Cover.Mark (Fin n))) :
      Batch40.raw (populationBatch (representative k hn p.isLt x H) L) k y =
      ∑ b, f H L b := by
    unfold f
    rw [←sum_filter,filter_mem_eq_inter,univ_inter];rfl
  simp_rw [eq]
  simp_rw [sum_comm (s:=batches _ _) (t:=univ)]
  rw [sum_comm (s:=Reentry.Uniform2754.HighSource.LateCount.Full.regions _ _ _ _)]
  apply sum_le_sum
  intro b _
  unfold runBill
  split
  next e =>
    have old := oldEvidence q same e
    obtain ⟨H,hH,hb⟩ := regionCover k hn p.isLt x b old.1
    refine le_trans ?_ (single_le_sum (f:=fun H => ∑ L ∈ batches (p:=p)
      (representative k hn p.isLt x H) m,f H L b) (fun _ _ => sum_nonneg fun _ _ => nn ..) hH)
    let L := chooseList k p m x b
    have w : L ∈ batches (p:=p) (representative k hn p.isLt x H) m :=
      mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,old,hb⟩)
    refine le_trans ?_ (single_le_sum (f:=fun L => f H L b) (fun _ _ => nn ..) w)
    unfold f
    rw [if_pos]
    unfold L chooseList
    rw [dif_pos old]
    refine Fintype.mem_piFinset.mpr fun i => (takeTicket _ _).mpr ⟨hb i,?_⟩
    intro u hu z
    rw [←z]
    exact (Cover.Band.Trail.after _ old.2.choose_spec.1 _ hu).1.2.2.2
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => nn ..

def atRegion (k : Fin 3) (p : Fin 44) (d : Fin 9) (hn : 0<n) (x : Ticket) :=
  ∑ H ∈ Reentry.Uniform2754.HighSource.LateCount.Full.regions k hn p.isLt x,
    let v := representative k hn p.isLt x H
    probability (Reentry.Uniform2754.HighSource.history v.H) *
      ∑ xs ∈ batches (p:=p) v d,Batch40.costOf (p:=p) v xs

theorem regionBound (k : Fin 3) (hn : 0<n) (d : Fin 9) (lo : 36≤p.val) (hi : p.val<40)
    (x : Ticket) : avg (runBill (n:=n) k p d x) ≤ atRegion k p d hn x := by
  have q : SamePast k p.val x x := ⟨rfl,rfl,fun _ _ => rfl⟩
  refine le_trans (div_le_div_of_nonneg_right (sumRegions hn q rfl d) (Nat.cast_nonneg _)) ?_
  rw [atRegion,sum_div]
  refine sum_le_sum fun H hH => ?_
  dsimp only
  rw [sum_div,mul_sum]
  obtain ⟨b,_,gen⟩ := builtFrom k hn p.isLt x hH
  exact sum_le_sum fun _ h => Batch40.priced _ h lo hi gen

def total (k : Fin 3) (p : Fin 44) (i : Fin 28) :=
  ∑ d : Fin 9,if ordered p d then scale k i *
      (Load.unitCap k * avg (atRegion k p d (Nat.succ_pos i.val))) else 0

theorem middle (k : Fin 3) (i : Fin 28) (lo : 36≤p.val) (hi : p.val<40) :
    Late.direct p k i ≤ total k p i := by
  unfold Late.direct total
  apply sum_le_sum
  intro d _
  split
  next ord =>
    unfold Late.part
    apply mul_le_mul_of_nonneg_left _ (by unfold scale Load.commonPrice Load.common;positivity)
    exact (outerDraw k _ hi ord).trans (mul_le_mul_of_nonneg_left
      (avgMono (regionBound k _ _ lo hi)) (Load.capPos k))
  exact le_rfl
#print axioms middle

end Fourth
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
