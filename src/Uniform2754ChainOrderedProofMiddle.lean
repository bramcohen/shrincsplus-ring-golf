import Uniform2754ChainOrderedProofSelect
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 560000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

variable {p : Fin 44} {d g t : ℕ}

def spliceBits (t : ℕ) (z : Ticket × Bits d) :=
  (Wide.replace z.1 t z.2,read (Event.path 0 z.1) t d)

theorem involBits (hi : t+d ≤ 46) : Function.Involutive (spliceBits (d:=d) t) := by
  rintro ⟨y,b⟩
  refine Prod.ext ?_ (Wide.extract 0 y t b hi)
  change Wide.replace (Wide.replace y t b) t (read (Event.path 0 y) t d) = y
  apply Wide.draw.injective
  simp only [Wide.replace,Equiv.apply_symm_apply]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  funext i
  dsimp only
  by_cases h : t ≤ i.val ∧ i.val<t+d
  · rw [dif_pos h]
    change Event.turn y (t+(i.val-t)) = Event.turn y i.val
    rw [Nat.add_sub_of_le h.1]
  · rw [dif_neg h,dif_neg h]

theorem resampleBits (t d : ℕ) (hi : t+d ≤ 46) (F : Ticket → ℚ) :
    avg F = avg (fun x => avg (fun b : Bits d => F (Wide.replace x t b))) := by
  rw [avgExtra (B:=Bits d) F,avgCongr (involBits hi).toPerm,avgProd (A:=Ticket) (B:=Bits d)]
  rfl

def rolledTarget (p : Fin 44) (x : Ticket) (b : Bits (36-(p.val+1))) :=
  Wide.replace x (p.val+1) b

theorem rolledFrame (hi : p.val ≤ 35) (b : Bits (36-(p.val+1))) :
    firstFrame k (rolledTarget p x b) p.val = firstFrame k x p.val := by
  have e : (Event.path k (rolledTarget p x b)).dir p.val=(Event.path k x).dir p.val :=
    Wide.before _ _ _ (by omega) (by omega)
  have q : (Event.path k (rolledTarget p x b)).site p.val=(Event.path k x).site p.val :=
    Wide.start _ _ _ _ (by omega) (by omega)
  rw [firstFrame,firstFrame,Sibling,Sibling,e,q]

theorem rolledPos (hi : p.val ≤ 35) (b : Bits (36-(p.val+1))) (a : Bits (36-(p.val+1+g))) :
    slicePos k (rolledTarget p x b) p g a = slicePos k x p g a := by
  let s := min 36 (p.val+1+g)
  let t := s-(p.val+1)
  have hs : p.val+1+t=s := by unfold t s;omega
  have q (z : Ticket) : (firstFrame k z p.val).atSite t
      ((carry k z p g z).site s) (size t - Bool.toNat false) := by
    have e := walking (j:=p.val) (k:=k) (x:=z) (Event.path k z) false
      (!((firstFrame k z p.val).turnBit (Event.turn z (p.val+1+g))))
      (by unfold t s;omega : t ≤ g)
    rw [hs] at e
    exact e
  have v := q (rolledTarget p x b)
  rw [rolledFrame hi] at v
  have e := samePoint v (q x)
  apply Fin.ext
  unfold slicePos
  dsimp only
  rw [show (carry k (rolledTarget p x b) p g (rolledTarget p x b)).site (min 36 (p.val+1+g)) =
      (carry k x p g x).site (min 36 (p.val+1+g)) from e]
#print axioms rolledPos
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 560000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

variable {p : Fin 44} {g : ℕ}

theorem sliceOnto (hi : p.val ≤ 35) (a : Bits (36-(p.val+1+g))) :
    ∃ y, sliceCode k x p g y = a := by
  let t := p.val+1+g
  let b : Bits (36-t) := fun i => if i.val=0 then !(a i) else a i
  by_cases q : 36 ≤ t
  · exact ⟨x,funext fun i => by have := i.isLt;unfold t at q;omega⟩
  let y := Wide.replace x t b
  have e : read (Event.path k y) t (36-t) = b := Wide.extract _ _ _ _ (by omega)
  refine ⟨y,funext fun i => ?_⟩
  have v := congrFun e i
  change Event.turn y (t+i.val) = if i.val=0 then !(a i) else a i at v
  unfold sliceCode read
  rw [min_eq_right (show p.val+1+g ≤ 36 by unfold t at q;omega)]
  change (carry k x p g y).dir (t+i.val) = a i
  rw [carryDir _ _ _ _ _ (Nat.le_add_right _ _),v]
  change (if t+i.val=t then _ else _) = _
  by_cases z : i.val=0 <;> simp [z]

theorem beginsAt (y : Ticket) :
    (carry k x p g y).site (p.val+1)=(Event.path k x).site (p.val+1) := by
  have a : (firstFrame k x p.val).atSite 0 ((carry k x p g y).site (p.val+1)) 1 := by
    have q := walking (j:=p.val) (k:=k) (x:=x) (Event.path k y) false
      (!((firstFrame k x p.val).turnBit (Event.turn y (p.val+1+g)))) (Nat.zero_le g)
    rw [Bool.toNat_false,Nat.cast_zero,sub_zero,show size 0=1 by rfl] at q
    exact q
  exact samePoint a (anchor k x p.val)

theorem oneTarget (lo : 32 ≤ p.val) (hi : p.val ≤ 35) (a : Bits (36-(p.val+1+g))) :
    ∃! b, slicePos k (rolledTarget p x b) p g a = (Event.path k (rolledTarget p x b)).site 36 := by
  obtain ⟨y,q⟩ := sliceOnto (k:=k) (x:=x) hi a
  let d := 36-(p.val+1)
  let c := read (carry k x p g y) (p.val+1) d
  have ht : p.val+1+d=36 := by unfold d;omega
  have eq (b : Bits d) :
      (Event.path k (rolledTarget p x b)).site 36 = (carry k x p g y).site 36 ↔ b=c := by
    have u := position (Event.path k (rolledTarget p x b)) (p.val+1) d
    have v := position (carry k x p g y) (p.val+1) d
    unfold rolledTarget at u
    rw [ht,Wide.start _ _ _ _ le_rfl (by omega),Wide.extract _ _ _ _ (by omega)] at u
    rw [ht,beginsAt] at v
    rw [Fin.ext_iff]
    unfold rolledTarget
    rw [u,v]
    change _ = ((_ * 2^d+encode d c)%2049) ↔ b=c
    constructor
    · intro e
      have h := Nat.pow_le_pow_right (show 0<2 by decide) (show d ≤ 3 by omega)
      change 2^d ≤ 8 at h
      have m := Reentry.small d b
      have n := Reentry.small d c
      exact faithful d (by omega)
    exact fun r => by rw [r]
  refine ⟨c,?_,?_⟩
  · dsimp only
    rw [rolledPos hi,← q,← sliceExact hi]
    exact ((eq c).mpr rfl).symm
  intro b h
  rw [rolledPos hi,← q,← sliceExact hi] at h
  exact (eq b).mp h.symm
#print axioms oneTarget
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 560000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial Reentry.Paired
variable {p : Fin 44} {g : ℕ}

theorem onePrice (lo : 32 ≤ p.val) (hi : p.val ≤ 35) (a : Bits (36-(p.val+1+g))) (F : Status → ℚ) :
    (∑ b, F (liveBit (slicePos k (rolledTarget p x b) p g a)
      (Event.path k (rolledTarget p x b)))) =
      F .centered + ((2:ℚ)^(36-(p.val+1))-1)*F .pending := by
  obtain ⟨c,h,u⟩ := oneTarget (k:=k) (x:=x) lo hi a
  rw [←add_sum_erase _ _ (mem_univ c)]
  congr 1
  · rw [liveBit,if_pos h]
  have z : (∑ b ∈ univ.erase c, F (liveBit (slicePos k (rolledTarget p x b) p g a)
      (Event.path k (rolledTarget p x b)))) = ∑ _b ∈ univ.erase c, F .pending := by
    apply sum_congr rfl
    intro b hb
    rw [liveBit,if_neg (fun e => (mem_erase.mp hb).1 (u b e))]
  rw [z,sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ c),card_univ,bitCount,
      Nat.cast_sub (by exact Nat.one_le_pow _ _ (by decide)),Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]

theorem middlePrice (lo : 32 ≤ p.val) (hi : p.val ≤ 35) (g : ℕ)
    (M : ℚ) (F : Status → ℚ) :
    avg (fun b => ∑ a : Bits (36-(p.val+1+g)), sliceMass p g M *
      F (liveBit (slicePos k (rolledTarget p x b) p g a) (Event.path k (rolledTarget p x b)))) =
      M*2^(p.val+1+g-36) * (F .centered + ((2:ℚ)^(36-(p.val+1))-1)*F .pending) /
      2^(36-(p.val+1)) := by
  rw [avg,sum_comm]
  simp only [← mul_sum,onePrice lo hi,sum_const,nsmul_eq_mul,card_univ,bitCount,Nat.cast_pow,Nat.cast_ofNat]
  unfold sliceMass
  field_simp
#print axioms middlePrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 560000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial PhysicalRanks Reentry.Paired
variable {I : Type} [Fintype I] [DecidableEq I] {p : Fin 44} {g : ℕ} {H : Ticket → Prop}

def withRole (i : I) (p : Fin 44) (g : ℕ) (st : I → Status) (r : I → ℚ) (s : Status) :=
  trailPrice (fun j : Option I => j.elim s (fun a => if a=i then .pending else st a))
    (fun j => j.elim (liveRate s) (fun a => if a=i then oldFee p g else r a))

theorem normalizedSplice (i : I) (U : I → Finset Ticket) (sel : U i = batchOf H)
    (free : Exposed k (p.val+1+g) H) (later : Exposed k (p.val+1+g+1) H)
    (lo : 32 ≤ p.val) (hi : p.val ≤ 35) (u : g ≤ 8) (pre : p.val+1+g < 44)
    (start : ∀ y ∈ U i, (firstFrame k x p.val).atSite g
      ((Event.path k y).site (p.val+1+g)) (1024+size g))
    (st : I → Status) (M r : I → ℚ)
    (mass : M i=((U i).card:ℚ))
    (h : ∀ j, j ≠ i → Flex.Input (Event.path k) (Event.path k x) (U j)
      (st j) (fun b => if b then M j*r j else M j)) :
    (∑ a ∈ Fintype.piFinset U, avg (finalMean (Event.path k x) (Event.path k ∘ a))) ≤
      ∑ b, sliceMass p g (∏ j, M j) * withRole i p g st r
        (liveBit (slicePos k x p g b) (Event.path k x)) := by
  rcases (U i).eq_empty_or_nonempty with e|nonempty
  · have empty : Fintype.piFinset U=∅ := by
      apply eq_empty_of_forall_notMem
      intro a ha
      have m := Fintype.mem_piFinset.mp ha i
      rw [e] at m
      exact notMem_empty _ m
    have z : ∏ j, M j = 0 := prod_eq_zero (mem_univ i) (by rw [mass,e,card_empty,Nat.cast_zero])
    simp [empty,z,sliceMass]
  have mc : 0<((U i).card:ℚ) := Nat.cast_pos.mpr (card_pos.mpr nonempty)
  apply le_of_mul_le_mul_right _ mc
  refine (liftedPrice (x:=x) i U sel free later lo hi u pre start st M r h).trans_eq ?_
  rw [sum_mul]
  refine sum_congr rfl fun b _ => ?_
  have eq : (fun a => if a=i then ((U i).card:ℚ) else M a)=M := by
    funext a
    by_cases e : a=i
    · subst a;rw [if_pos rfl,mass]
    rw [if_neg e]
  rw [Fintype.prod_option]
  unfold sliceMass withRole
  simp only [Option.elim,eq]
  ring

theorem grantBound (i : I) (x : Ticket) (U : Bits (36-(p.val+1)) → I → Finset Ticket)
    (sel : ∀ b, U b i = batchOf H)
    (free : Exposed k (p.val+1+g) H) (later : Exposed k (p.val+1+g+1) H)
    (lo : 32 ≤ p.val) (hi : p.val ≤ 35) (u : g ≤ 8) (pre : p.val+1+g < 44)
    (start : ∀ y ∈ batchOf H, (firstFrame k x p.val).atSite g
      ((Event.path k y).site (p.val+1+g)) (1024+size g))
    (st : I → Status) (M r : I → ℚ) (mass : M i=((batchOf H).card:ℚ))
    (h : ∀ b j, j ≠ i → Flex.Input (Event.path k) (Event.path k (rolledTarget p x b)) (U b j)
      (st j) (fun t => if t then M j*r j else M j)) :
    let F := withRole i p g st r
    avg (fun b => ∑ a ∈ Fintype.piFinset (U b),
       avg (finalMean (Event.path k (rolledTarget p x b)) (Event.path k ∘ a))) ≤
      (∏ j, M j)*2^(p.val+1+g-36) *
        (F .centered + ((2:ℚ)^(36-(p.val+1))-1)*F .pending) / 2^(36-(p.val+1)) := by
  intro F
  rw [←middlePrice (k:=k) (x:=x) lo hi g _ F]
  apply avgMono
  intro b
  refine normalizedSplice i (U b) (sel b) free later lo hi u pre ?_ st M r ?_ (h b)
  · rw [sel,rolledFrame hi];exact start
  rw [sel];exact mass
#print axioms grantBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 560000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial Reentry.Paired
variable {y : Ticket} {d : ℕ}

structure SamePast (k : Fin 3) (j : ℕ) (x y : Ticket) : Prop where
  owner : Event.owner k y=Event.owner k x
  turns : Event.turn y j=Event.turn x j
  sites : ∀ i ≤ j+1, (Event.path k y).site i=(Event.path k x).site i

theorem pastWide (z : Bits d) (hi : j≤43) :
    SamePast k j x (Wide.replace x (j+1) z) := by
  refine ⟨Fin.ext (congrArg (fun z : Fin 64 => z.val % Event.width k) (Wide.owner x (j+1) z)),
    Wide.before _ _ _ (by omega) (by omega),fun i l => Wide.start _ _ _ _ l (by omega)⟩

theorem pastFrame (q : SamePast k j x y) :
    firstFrame k y j=firstFrame k x j := by
  have t : (Event.path k y).dir j=(Event.path k x).dir j := q.turns
  rw [firstFrame,firstFrame,Sibling,Sibling,q.sites j (by omega),t]

def carried (q : SamePast k j x y) : Population k n j y where
  H := v.H
  R := v.R
  C := v.C
  U := v.U
  disjoint := v.disjoint
  separate := v.separate
  all := v.all
  r := v.r
  d := v.d
  inner := v.inner
  valid := v.valid
  unique := v.unique
  stable := v.stable
  stay := v.stay
  untouched := by
    intro a m
    rw [q.owner]
    exact v.untouched a m
  center := by
    intro a m t h
    rw [q.sites _ le_rfl]
    exact v.center a m t h
  site := by
    intro a m t h
    have e : (Event.path k y).dir j=(Event.path k x).dir j := q.turns
    rw [releaseFrame,q.sites _ (v.valid a m).2.1,e]
    exact v.site a m t h

def atStart (k : Fin 3) (j : ℕ) (x : Ticket) (a : Fin n) (H : Fin n → Ticket → Prop)
    (live : Bool) := (batchOf (H a)).filter fun z => decide ((Event.path k z).site 36 =
      (Event.path k x).site 36) = live

theorem standardInput (q : SamePast k j x y) (lo : 32 ≤ j) (hi : j ≤ 35) (a : Fin n)
    (live : Bool) :
    let V := atStart k j y a v.H live
    let M := ((batchOf (v.H a)).card:ℚ)
    let r := (1:ℚ)/2^(min 11 (36-begins v a))
    Flex.Input (Event.path k) (Event.path k y) V
      (if live then .centered else .pending)
      (fun b => if live then M*r else if b then M*ratePer v a else M) := by
  intro V M r
  have s : V ⊆ batchOf (v.H a) := filter_subset .. 
  cases live with
  | false =>
    refine freshInput (carried v q) a lo hi _ s ?_
    intro z hz
    exact of_decide_eq_false (mem_filter.mp hz).2
  | true =>
    have on (z : Ticket) (hz : z ∈ V) : (Event.path k z).site 36=(Event.path k y).site 36 :=
      of_decide_eq_true (mem_filter.mp hz).2
    have e : begins v a ≤ 36 := by
      unfold begins
      split
      next h => exact (v.valid a h).2.1.trans (by omega)
      split <;> omega
    exact centerInput (sparsePoint (freeFresh v a) e (by decide) _ _ s on) on
#print axioms standardInput
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 560000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial Reentry.Paired
variable {y : Ticket}

theorem currentOff (q : SamePast k j x y) (lo : 32 ≤ j) (hi : j ≤ 35)
    (a : Fin n) (m : a ∈ v.C) :
    ((atStart k j y a v.H false).card:ℚ) ≤
      ((batchOf (v.H a)).card:ℚ) * (1-1/2^(36-(j+1))) := by
  let d := 36-(j+1)
  let t := j+1
  let B := batchOf (v.H a)
  let w := Event.path k y
  let S := B.filter (fun z => (Event.path k z).site 36=w.site 36)
  let c := read w t d
  have ht : t+d=36 := by unfold t d;omega
  have inj := (involBits (show t+d ≤ 46 by omega)).injective
  have sub : B.card ≤ (S ×ˢ (univ : Finset (Bits d))).card := by
    apply card_le_card_of_injOn (fun z => spliceBits t (z,c))
    · intro z hz
      have h : v.H a z := (takeTicket _ _).mp hz
      have e : (Event.path k z).site t=w.site t := (v.center a m z h).trans (q.sites t le_rfl).symm
      refine mem_product.mpr ⟨mem_filter.mpr ⟨(takeTicket _ _).mpr
        (v.stay a m t le_rfl d z c h),?_⟩,mem_univ _⟩
      change (Event.path k (Wide.replace z t c)).site 36 = w.site 36
      rw [←ht,Fin.ext_iff,position _ t d,position w t d,Wide.start k z t c le_rfl (by omega),
        Wide.extract k z t c (by omega),e]
    exact fun _ _ _ _ eq => congrArg Prod.fst (inj eq)
  rw [card_product,card_univ,bitCount] at sub
  have sc : (B.card:ℚ)*(1/2^d) ≤ S.card := by
    rw [mul_one_div,div_le_iff₀ (by positivity)]
    exact_mod_cast sub
  have card : (atStart k j y a v.H false).card + S.card = B.card := by
    have e : atStart k j y a v.H false =
        B.filter (fun z => (Event.path k z).site 36 ≠ w.site 36) := by
      ext z
      simp [atStart,B,w]
    rw [e,add_comm]
    exact card_filter_add_card_filter_not _
  have card' : ((atStart k j y a v.H false).card:ℚ) + S.card = B.card := by exact_mod_cast card
  change _ ≤ (B.card:ℚ)*(1-1/2^d)
  rw [mul_sub,mul_one];linarith
#print axioms currentOff
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 560000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial Reentry.Partial.Flex Reentry.Paired
variable {y : Ticket}

theorem offInput (q : SamePast k j x y) (lo : 32 ≤ j) (hi : j ≤ 35)
    (a : Fin n) (m : a ∈ v.C) :
    let V := atStart k j y a v.H false
    let M := ((batchOf (v.H a)).card:ℚ) * (1-1/2^(36-(j+1)))
    Input (Event.path k) (Event.path k y) V .pending
      (fun b => if b then M*(1/2^8) else M) := by
  intro V M
  have eq (z : Ticket) (hz : z ∈ batchOf (v.H a)) :
      (Event.path k z).site (j+1)=(Event.path k y).site (j+1) :=
    (v.center a m z ((takeTicket _ _).mp hz)).trans (q.sites _ le_rfl).symm
  have off (z : Ticket) (hz : z ∈ V) : (Event.path k z).site 36 ≠ (Event.path k y).site 36 :=
    of_decide_eq_false (mem_filter.mp hz).2
  have card := currentOff v q lo hi a m
  have nn : 0 ≤ M*(1/2^8) := mul_nonneg ((Nat.cast_nonneg _).trans card) (by positivity)
  apply Cold8.input _ card
  refine ⟨nn,off,?_⟩
  intro t s req T hs same
  rcases T.eq_empty_or_nonempty with rfl|⟨z,hz⟩
  · intro W e _
    rw [subset_empty.mp e,card_empty,Nat.cast_zero,zero_mul]
    exact nn
  have endt : t ≤ 44 := by rcases req with rfl|⟨_,r,_⟩|⟨r,_⟩ <;> omega
  have sub : T ⊆ batchOf (v.H a) := hs.trans (filter_subset _ _)
  have e := eq z (sub hz)
  have lt : j<35 := by
    by_contra! bad
    rw [show j+1=36 by omega] at e
    exact off z (hs hz) e
  have st : (firstFrame k y j).atSite 0 ((Event.path k z).site (j+1)) 1 := by
    rw [e];exact anchor ..
  let p : Fin 44 := ⟨j,by omega⟩
  have age := carrierDemand (p:=p) lo hi st (t:=t) (by rw [same z hz];exact req)
  have ht : t=44 := by omega
  subst t
  refine sparseMono _ (fixedLater (sparsity (v.stay a m)) sub (by omega) le_rfl (by omega)
    (fun x hx y hy => (eq x hx).trans (eq y hy).symm)
    (fun a ha b hb => (same a ha).trans (same b hb).symm)) (Subset.refl _) ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  interval_cases j <;> norm_num
#print axioms offInput
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 560000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial Reentry.Paired

theorem trailUpper {I : Type} {D : Cover.Band I} {l r gap s : ℤ} {L : List I}
    (e : D.Trail gap s l r L) : r ≤ s := by
  induction e with
  | done => exact le_rfl
  | take h _ _ ih => exact h.2.2.le.trans ih

theorem atRight {I : Type} {D : Cover.Band I} {l r gap s : ℤ} {L : List I}
    (e : D.Trail gap s l r L) (z : I) (hz : z ∈ L)
    (he : D.right z=s) : L.getLast? = some z := by
  induction e with
  | done => simp at hz
  | @take a b y ys h _ tail ih =>
    rcases List.mem_cons.mp hz with eq|m
    · subst z
      cases tail with
      | done => rfl
      | take k _ t => exact ((not_lt_of_ge (trailUpper t)) (he ▸ k.2.2)).elim
    have q := ih m
    cases ys with
    | nil => simp at m
    | cons _ _ => exact q

theorem endMark (e : realization k x j h b xs)
    (z : Cover.Mark (Fin n)) (hz : z ∈ xs) :
    z.x = size z.i ↔ xs.getLast? = some z := by
  have u := (Cover.Band.Trail.after _ e _ hz).1
  have le : z.i < h := u.1
  have q : z.x ≤ size z.i := u.2.2.1
  constructor
  · intro f
    refine atRight e _ hz ?_
    change Cover.R h z.i z.x = size h
    have m : size h = (2*size z.i)*size (h-z.i-1) := by
      rw [←show size (z.i+1) = 2*size z.i by rw [size_add]; unfold size;ring,←size_add,
          show z.i+1+(h-z.i-1)=h by omega]
    rw [Cover.R,f,min_eq_left]
    rw [m]
    exact mul_le_mul_of_nonneg_right (by omega) (by have := size_pos (h-z.i-1);omega)
  intro r
  apply finish le _ q
  have last {I : Type} {D : Cover.Band I} {l r gap s : ℤ} {L : List I}
      (d : D.Trail gap s l r L) (v : I) (p : L.getLast? = some v) : D.right v=s := by
    induction d with
    | done => simp at p
    | @take a b y ys _ _ tail ih =>
      cases ys with
      | nil =>
        have eq : y=v := Option.some.inj p
        subst v;cases tail;rfl
      | cons _ _ => exact ih p
  exact last e _ r
#print axioms endMark
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
