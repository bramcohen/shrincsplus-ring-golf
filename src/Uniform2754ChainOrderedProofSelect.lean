import Uniform2754ChainOrderedProofFiltered
import Uniform2754ChainOrderedProofSplice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Reentry.Partial Reentry.Partial.Flex
open scoped Classical
noncomputable section
set_option maxHeartbeats 520000
set_option maxRecDepth 14000
variable {I X : Type} [Fintype I] [DecidableEq I] {w : Path}


def pickLive (i : I) (k : Bundle8 I) := ((k.2.1 i).atSlot 0).live

theorem selectedLive {p : X → Path} {S : I → Finset X}
    {R : Ranks I} {g : I → Status} (i : I) (side : Bool) (on : (g i).live=true)
    (force : ∀ x ∈ S i,(Reentry.slot (p x) w 36 0).live=side)
    (t : Reentry.Partial.Whole I) (b : PhysicalRanks.Column) (a : I → X × PhysicalRanks.Column)
    (v : Flex.valid w R g t) (ha : a ∈ t.winning p w S b) :
    pickLive i (tag8 t) = side := by
  have mem := Fintype.mem_piFinset.mp (mem_filter.mp ha).1 i
  have q : (a i).1 ∈ Reentry.Partial.pool p w (S i) (t.run i) := by
    rw [Reentry.Partial.Whole.space] at mem
    split at mem
    · exact (mem_filter.mp (mem_product.mp mem).1).1
    have fit := v.2.1.1 i
    have none : t.marks i = Option.none := by
      cases e : t.marks i with
      | none => rfl
      | some z =>
        have eq := fit.2.1
        rw [(fit.2.2 z e).1,on] at eq
        contradiction
    rw [none,Reentry.Partial.bandBox] at mem
    exact (mem_product.mp mem).1
  obtain ⟨h,m⟩ := mem_filter.mp q
  change ((t.run i).atSlot 0).live=side
  rw [←m.2 0 (by decide)]
  exact force _ h
theorem selectedTable (P : I → X → Path) (U : I → Finset X)
    (g : I → Status) (W : I → Bool → ℚ) (h : ∀ i, Input (P i) w (U i) (g i) (W i))
    (i : I) (side : Bool) (on : (g i).live=true)
    (force : ∀ x ∈ U i,(Reentry.slot (P i x) w 36 0).live=side) :
    (∑ a ∈ Fintype.piFinset U, avg (finalMean w (fun i => P i (a i)))) ≤
      avg (selectedPay (pickLive i) side W g) := by
  have b := selectedMean (pickLive i) side (fun j => taggedInput j P (U j) _ _ (h j))
    (fun _ => selectedLive i side on (by
      intro a ha
      obtain ⟨y,m,rfl⟩ := mem_map.mp ha
      exact force _ m))
  refine le_trans (le_of_eq ?_) b
  refine sum_bij' (fun y _ i => (i,y i)) (fun z _ i => (z i).2) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro y hy
    exact Fintype.mem_piFinset.mpr fun i => mem_map.mpr ⟨y i,Fintype.mem_piFinset.mp hy i,rfl⟩
  · intro z hz
    apply Fintype.mem_piFinset.mpr
    intro i
    obtain ⟨a,m,q⟩ := mem_map.mp (Fintype.mem_piFinset.mp hz i)
    rw [←q]
    exact m
  · exact fun _ _ => rfl
  intro z hz
  funext i
  obtain ⟨a,m,q⟩ := mem_map.mp (Fintype.mem_piFinset.mp hz i)
  change (i,(z i).2)=z i
  rw [←q]
  rfl

theorem combinedTable (P : Bool → I → X → Path) (U : Bool → I → Finset X)
    (g : I → Status) (W : I → Bool → ℚ) (w : Bool → Path)
    (h : ∀ s i, Input (P s i) (w s) (U s i) (g i) (W i))
    (i : I) (on : (g i).live=true)
    (force : ∀ s, ∀ x ∈ U s i,(Reentry.slot (P s i x) (w s) 36 0).live=s) :
    (∑ s, ∑ a ∈ Fintype.piFinset (U s), avg (finalMean (w s) (fun i => P s i (a i)))) ≤
      Reentry.Partial.Flex.amount W g table8 := by
  refine (sum_le_sum (fun s _ => selectedTable (P s) (U s) g W (h s) i s on (force s))).trans_eq ?_
  rw [Fintype.sum_bool]
  exact selectedTotal (pickLive i) W g
#print axioms combinedTable
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 520000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial PhysicalRanks Reentry.Paired
variable {I : Type} [Fintype I] [DecidableEq I] {g : ℕ}

def side36 (x : Ticket) := decide (Event.turn x 36 ≠ Event.turn x 35)

theorem at36 (y : Ticket) :
    (carry k x 35 g y).site 36=(Event.path k x).site 36 := by
  have a : (firstFrame k x 35).atSite 0 ((carry k x 35 g y).site 36) 1 := by
    have q := walking (j:=35) (k:=k) (x:=x) (Event.path k y) false
      (!((firstFrame k x 35).turnBit (Event.turn y (36+g)))) (Nat.zero_le g)
    rw [Bool.toNat_false,Nat.cast_zero,sub_zero,show size 0=1 by rfl] at q
    exact q
  exact samePoint a (anchor k x 35)

theorem bit36 (y : Ticket) (u : 0 < g) :
    (Reentry.slot (carry k x 35 g y) (Event.path k x) 36 0).live=side36 x := by
  have h : (carry k x 35 g y).dir 36=(firstFrame k x 35).turnBit false := by
    simp [carry,walk,travel,show 36 < 35+1+g by omega]
  unfold Reentry.slot Reentry.event
  rw [Nat.add_zero]
  simp only [emit,at36,if_pos rfl,if_true,h]
  change (if (if !(Event.turn x 35) then !false else false)=Event.turn x 36 then
    Reentry.Event.follow else Reentry.Event.depart).live=decide (Event.turn x 36 ≠ Event.turn x 35)
  cases Event.turn x 35 <;> cases Event.turn x 36 <;> decide

theorem pairedPrice (i : I) (X : Bool → Ticket) (U : Bool → I → Finset Ticket)
    (H : Bool → Ticket → Prop) (sel : ∀ s, U s i = batchOf (H s))
    (free : ∀ s, Exposed k (36+g) (H s))
    (u : g ≤ 8) (pre : 36+g < 44) (pos : 0 < g) (orient : ∀ s, side36 (X s)=s)
    (start : ∀ s, ∀ y ∈ U s i, (firstFrame k (X s) 35).atSite g
      ((Event.path k y).site (36+g)) (1024+size g))
    (st : Option I → Status) (W : Option I → Bool → ℚ) (center : st none=.centered)
    (h : ∀ s j, Flex.Input (ticketRoles k (X s) 35 g i j) (Event.path k (X s))
      (padSet (U s) i j) (st j) (W j)) :
    (∑ s, (∑ a ∈ Fintype.piFinset (U s), avg (finalMean (Event.path k (X s)) (Event.path k ∘ a))) *
      (U s i).card) ≤ Flex.amount W st table8 := by
  refine (sum_le_sum (fun s _ => spliceActual (p:=35) (g:=g) (x:=X s) i (U s) (sel s) (free s)
    (by decide) u pre (start s))).trans ?_
  refine combinedTable (fun s => ticketRoles k (X s) 35 g i) (fun s => padSet (U s) i) st W
    (fun s => Event.path k (X s)) h none (by rw [center];rfl) ?_
  intro s y _
  exact (bit36 (k:=k) (x:=X s) y pos).trans (orient s)
#print axioms pairedPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 520000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial PhysicalRanks Reentry.Paired
variable {I : Type} [Fintype I] [DecidableEq I] {g : ℕ}

def fixed36 (x : Ticket) (s : Bool) := force 35 (if s then 1 else 0) 1 x

theorem oriented36 (x : Ticket) (s : Bool) : side36 (fixed36 x s)=s := by
  have q := forced 35 (if s then 1 else 0) 1 x (by decide) 0 (by decide)
  change Event.turn (fixed36 x s) 36=Event.turn (fixed36 x s) 35 ↔ 0=(if s then 1 else 0) at q
  unfold side36
  cases s <;> simp [q]

theorem resample36 (F : Ticket → ℚ) :
    avg F = avg (fun x => (∑ s, F (fixed36 x s))/2) := by
  rw [←stopped_eq 35 1 _ (by decide),stopped,show 1+1=2 by rfl,sum_range_succ,sum_range_one]
  simp only [Fintype.sum_bool,avg,←sum_div,sum_add_distrib,fixed36,if_true,Bool.false_eq_true,
    if_false,show len 1 0=1 by rfl,show len 1 1=1 by rfl,pow_one]
  ring

theorem amountProduct (g : I → Status) (M r : I → ℚ) :
    Flex.amount (fun j b => if b then M j*r j else M j) g table8 =
      (∏ i,M i) * trailPrice g r := by
  unfold Flex.amount trailPrice
  rw [mul_sum]
  refine sum_congr rfl fun s hs => ?_
  have c : (∏ i,M i) = (∏ i ∈ Flex.centers g,M i)*(∏ i ∈ Flex.others g,M i) :=
    (prod_filter_mul_prod_filter_not univ (fun i => (g i).live=true) M).symm
  rw [c,←prod_sdiff (mem_powerset.mp hs),Flex.weight]
  simp only [Bool.false_eq_true,if_false,if_true,prod_mul_distrib]
  ring

theorem halve36 (i : I) (x : Ticket) (U : I → Finset Ticket)
    (H : Ticket → Prop) (sel : U i = batchOf H)
    (free : Exposed k (36+g) H) (later : Exposed k (36+g+1) H)
    (pre : 36+g < 44) (pos : 0 < g)
    (start : ∀ s, ∀ y ∈ U i, (firstFrame k (fixed36 x s) 35).atSite g
      ((Event.path k y).site (36+g)) (1024+size g))
    (st : I → Status) (M r : I → ℚ)
    (hh : ∀ s j, j ≠ i → Flex.Input (Event.path k) (Event.path k (fixed36 x s)) (U j)
      (st j) (fun b => if b then M j*r j else M j))
    (nonempty : (U i).Nonempty) :
    let C := ((U i).card:ℚ)
    let S := fun j : Option I => j.elim Status.centered (fun a => if a=i then .pending else st a)
    let B := fun j : I => if j=i then C else M j
    let R := fun j : Option I => j.elim (1:ℚ) (fun a => if a=i then oldFee 35 g else r a)
    (∑ s, ∑ a ∈ Fintype.piFinset U,
      avg (finalMean (Event.path k (fixed36 x s)) (Event.path k ∘ a))) / 2 ≤
       2^(g-1) * (∏ j, B j) * trailPrice S R := by
  intro C S B R
  let D := fun j : Option I => j.elim (C*2^g) B
  have h : ∀ s j, Flex.Input (ticketRoles k (fixed36 x s) 35 g i j) (Event.path k (fixed36 x s))
      (padSet U i j) (S j) (fun b => if b then D j * R j else D j) := by
    intro s j
    cases j with
    | none =>
      simp only [ticketRoles,padSet,S,D,R,Option.elim,mul_one,ite_self,C,sel]
      have z := carryInput (p:=35) (g:=g) (x:=fixed36 x s) (by change 36≤36+g;omega) pre.le
        free (fun a _ => at36 a)
      rw [show (35 : Fin 44).val+1+g-36=g by change 36+g-36=g;omega] at z
      exact z
    | some j =>
      by_cases e : j=i
      · subst j
        simp only [ticketRoles,padSet,S,D,R,B,Option.elim,if_pos rfl,if_true,C,sel]
        exact oldInput (p:=35) (g:=g) (x:=fixed36 x s) (by decide) (by decide) (by omega) pre later
      simp only [ticketRoles,padSet,S,D,R,B,Option.elim,if_neg e]
      exact hh s j e
  have a := pairedPrice (g:=g) i (fixed36 x) (fun _ => U) (fun _ => H)
    (fun _ => sel) (fun _ => free) (by omega) pre pos (oriented36 x) start S
    (fun j b => if b then D j*R j else D j) rfl h
  rw [←sum_mul,amountProduct,Fintype.prod_option] at a
  have hc : 0<C := Nat.cast_pos.mpr (card_pos.mpr nonempty)
  rw [div_le_iff₀ (by norm_num : (0:ℚ)<2)]
  apply le_of_mul_le_mul_right _ hc
  refine a.trans_eq ?_
  simp only [D,Option.elim]
  rw [show (2:ℚ)^g=2^(g-1)*2 by rw [←pow_succ,Nat.sub_add_cancel pos]]
  ring
#print axioms halve36
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
