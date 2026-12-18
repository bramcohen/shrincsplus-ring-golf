import Alias29PinFlexEntry
import Alias29PinFlexTotal
import Uniform2754ChainOrderedProofAge
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial
@[irreducible] def batchOf {α : Type} [Fintype α] (H : α → Prop) := univ.filter H

theorem insideTicket {U V : Finset Ticket} (sub : U ⊆ V) {x : Ticket} (hx : x ∈ U) : x ∈ V :=
  sub hx

theorem takeTicket {α : Type} [Fintype α] (H : α → Prop) (y : α) : y ∈ batchOf H ↔ H y := by
  simp only [batchOf,mem_filter,mem_univ,true_and]

theorem castProduct (u n v : ℕ) (e : u * 2^n ≤ v) :
    (u:ℚ) * 2^n ≤ v := by exact_mod_cast e

theorem sparsity {H : Ticket → Prop} (stable : Exposed k j H) :
    Sparse (Event.path k) blank (batchOf H) j ((batchOf H).card:ℚ) := by
  intro T sub eq
  let d := 44-j
  by_cases hi : j ≤ 44
  · suffices T.card * 2^d ≤ (batchOf H).card by exact castProduct _ _ _ this
    rw [←bitCount d,←card_univ,←card_product]
    apply card_le_card_of_injOn (fun z => Wide.replace z.1 j z.2)
    · intro x hx
      have a : x.1 ∈ T := (mem_product.mp hx).1
      have f := insideTicket sub a
      rw [takeTicket] at f
      have z : H x.1 := f
      change Wide.replace x.1 j x.2 ∈ batchOf H
      exact (takeTicket H _).mpr (stable j le_rfl d x.1 x.2 z)
    intro x hx y hy e
    change Wide.replace x.1 j x.2=Wide.replace y.1 j y.2 at e
    have he := (eq x.1 (mem_product.mp hx).1 y.1 (mem_product.mp hy).1).2
    refine Prod.ext (Wide.draw.injective ?_) ?_
    · have q := congrArg Wide.draw e
      simp only [Wide.replace,Equiv.apply_symm_apply,Prod.mk.injEq] at q
      refine Prod.ext q.1 (Prod.ext ?_ q.2.2)
      funext i
      by_cases p : j ≤ i.val ∧ i.val<j+d
      · exact he i.val p.1 (by unfold d at p;omega)
      simpa only [dif_neg p] using congrFun q.2.1 i
    have bd : j+d≤46 := by unfold d;omega
    rw [←Wide.extract k x.1 j x.2 bd,←Wide.extract k y.1 j y.2 bd,e]
  rw [show 44-j=0 by omega,pow_zero,mul_one]
  exact Nat.cast_le.mpr (card_le_card sub)
#print axioms sparsity
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Reentry.Partial Reentry.Partial.Flex
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 14000
variable {X : Type} {p : X → Path} {w : Path} {U : Finset X} {M A : ℚ}

def Demand8 (w : Path) (t : ℕ) (y : Site) : Prop :=
  t=44 ∨
  (36≤t ∧ t<44 ∧ ∃ b, y=Reentry.source (w.site t) b) ∨
  (t<44 ∧ Reentry.Partial.Flex.stamp w (t,y))

structure Cold8 (p : X → Path) (w : Path) (U : Finset X) (M : ℚ) : Prop where
  lo : 0 ≤ M
  off : ∀ a ∈ U, (p a).site 36 ≠ w.site 36
  one : ∀ t y, Demand8 w t y → ∀ T ⊆ U, (∀ a ∈ T, (p a).site t=y) →
    Sparse p blank T t M

variable (h : Cold8 p w U M)
include h

theorem Cold8.run {r : Run} (v : r.valid8) (e : r.toll=1) :
    ((Reentry.Partial.pool p w U r).card:ℚ) ≤ bits8 r * M := by
  have d : r ≠ .dark := by rintro rfl; contradiction
  obtain ⟨_,l,k⟩ := Run.span8 v d
  let t := 36+r.first8
  let y := (Reentry.requirement (w.site t) (w.dir t) (r.atSlot r.first8)).1
  have demand : Demand8 w t y := by
    refine .inr (.inl ⟨by unfold t;omega,by unfold t;omega,?_⟩)
    have h := Run.arriving8 v e
    unfold y
    cases q : r.atSlot r.first8 <;> rw [q] at h <;>
      first | contradiction | exact ⟨_,rfl⟩
  have z := h.one t y demand (Reentry.Partial.pool p w U r) (filter_subset _ _)
    (fun _ hx => prescribedSite8 (w:=w) (mem_filter.mp hx).2 e)
  rw [bits8,mul_comm,←mul_div_assoc,mul_one]
  exact longPrice v d z (Subset.refl _) (w:=w) (fun _ hx => (mem_filter.mp hx).2)

theorem Cold8.pin {e : Pin} (hs : Reentry.Partial.Flex.stamp w e) (c : PhysicalRanks.Column) :
    ((U.filter fun x => extendedSite (p x) c e.1=e.2).card:ℚ) ≤ M := by
  let T := U.filter fun x => extendedSite (p x) c e.1=e.2
  rcases T.eq_empty_or_nonempty with empty|⟨v,hv⟩
  · change (T.card:ℚ) ≤ _
    rw [empty,card_empty,Nat.cast_zero]
    exact h.lo
  have hit := (mem_filter.mp hv).2
  have d : Demand8 w (min e.1 44) ((p v).site (min e.1 44)) := by
    by_cases l : e.1<44
    · rw [min_eq_left l.le]
      simp only [extendedSite,if_pos l.le] at hit
      rw [hit]
      exact .inr (.inr ⟨l,hs⟩)
    exact .inl (by omega)
  apply sparseCount (d:=min e.1 44) (p:=p)
  refine h.one _ _ d T (filter_subset _ _) ?_
  intro x hx
  have k := (mem_filter.mp hx).2.trans hit.symm
  by_cases q : e.1 ≤ 44
  · simpa only [extendedSite,if_pos q,min_eq_left q] using k
  rw [min_eq_right (by omega : 44 ≤ e.1)]
  simp only [extendedSite,if_neg q] at k
  exact singleStep k

theorem Cold8.input (total : (U.card:ℚ) ≤ A) :
    Input p w U .pending (fun b => if b then M else A) := by
  refine ⟨Or.inl rfl,?_,?_,?_,?_,?_⟩
  · intro e;cases e
    · exact (Nat.cast_nonneg _).trans total
    exact h.lo
  · intro v hv
    exact iff_of_false (h.off v hv) (by decide)
  · intro r v c
    by_cases e : r.toll=1
    · simpa only [e,decide_true,if_true] using h.run v e
    cases r with
    | dark =>
      have l : ((Reentry.Partial.pool p w U .dark).card:ℚ) ≤ A :=
        (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans total
      simpa [bits8,Run.finalBit8,Run.first8,Run.toll] using l
    | initial n => cases n <;> simp [Run.atSlot,Event.central,Status.live] at c
    | _ => exact (e rfl).elim
  · intro y _
    exact sparseCount (h.one 44 y (.inl rfl) _ (filter_subset _ _)
      (fun _ hx => (mem_filter.mp hx).2))
  intro e he
  rw [bandBox,←sum_boole,sum_product,sum_comm]
  simp only [sum_boole,if_true]
  refine (sum_le_sum (fun c _ => h.pin he c)).trans ?_
  rw [sum_const,card_univ,cardColumn,nsmul_eq_mul,Nat.cast_ofNat,mul_comm]
#print axioms Cold8.input
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial Reentry.Partial.Flex
variable {H : Ticket → Prop} {w : Path} {M : ℚ} {d t : ℕ}

theorem sparsePoint (free : Exposed k d H) (dt : d ≤ t) (hi : t ≤ 44) (s : Site)
    (T : Finset Ticket) (sub : T ⊆ batchOf H)
    (same : ∀ y ∈ T, (Event.path k y).site t = s) :
    Sparse (Event.path k) blank T t
      (((batchOf H).card:ℚ)*(1/2^(min 11 (t-d)))) := by
  let P := fun y => H y ∧ (Event.path k y).site t=s
  have z : probability P ≤ probability H * (1/2^(min 11 (t-d))) := pointAfter free dt (by omega) s
  have stable : Exposed k t P := (free.later dt).both (exposedSite k (by omega) s)
  refine sparseMono (Event.path k) (sparsity stable) ?_ ?_
  · intro y hy
    have z' := insideTicket sub hy
    rw [takeTicket] at z'
    have e : P y := ⟨z',same y hy⟩
    exact (takeTicket P _).mpr e
  have count (Q : Ticket → Prop) :
      probability Q = ((batchOf Q).card:ℚ) / Fintype.card Ticket := by
    unfold probability avg Masks.ind batchOf
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [count P,count H,div_mul_eq_mul_div] at z
  exact (div_le_div_iff_of_pos_right (by positivity : (0:ℚ) < Fintype.card Ticket)).mp z

theorem coldTicket (free : Exposed k d H) (cost : ℚ) (nonneg : 0 ≤ cost)
    (U : Finset Ticket) (sub : U ⊆ batchOf H)
    (off : ∀ y ∈ U, (Event.path k y).site 36 ≠ w.site 36)
    (due : ∀ y ∈ U, ∀ t, Demand8 w t ((Event.path k y).site t) →
       d ≤ t ∧ (1:ℚ)/2^(min 11 (t-d)) ≤ cost) :
    Input (Event.path k) w U .pending
      (fun b => if b then ((batchOf H).card:ℚ)*cost else ((batchOf H).card:ℚ)) := by
  apply Cold8.input _ (Nat.cast_le.mpr (card_le_card sub))
  refine ⟨mul_nonneg (Nat.cast_nonneg _) nonneg,off,?_⟩
  intro t s req T hs same
  rcases T.eq_empty_or_nonempty with rfl|⟨y,hy⟩
  · intro V e _
    rw [subset_empty.mp e,card_empty,Nat.cast_zero,zero_mul]
    exact mul_nonneg (Nat.cast_nonneg _) nonneg
  have hi : t ≤ 44 := by rcases req with rfl|⟨_,q,_⟩|⟨q,_⟩ <;> omega
  obtain ⟨st,f⟩ := due y (hs hy) t (by rw [same y hy];exact req)
  exact sparseMono (Event.path k) (sparsePoint free st hi s T (hs.trans sub) same) (Subset.refl _)
    (mul_le_mul_of_nonneg_left f (Nat.cast_nonneg _))

theorem actualDemand (lo : j ≤ 35) (a : Fin n) (X : Bucket n)
    (demand : Demand8 (Event.path k x) t ((Event.path k (X a)).site t)) :
    t=44 ∨ Appointment (k:=k) (j:=j) (x:=x) a X t := by
  rcases demand with z|⟨u,_,b,hit⟩|⟨_,m⟩
  · exact .inl z
  · exact .inr (.inr (.inl ⟨by omega,b,hit⟩))
  obtain ⟨g,l,_,z,zl,zh,eq⟩ := m
  simp only [Reentry.Partial.letter,Prod.mk.injEq] at eq
  have lt : j < 36+g.val := by omega
  refine .inr (.inl ⟨36+g.val,l,z,lt,eq.1,zl,by have := size_pos l;omega,?_⟩)
  change (siblingFrame (Event.path k x) (36+g.val)).atSite l
    ((Event.path k (X a)).site (36+g.val+1+l)) (1024+z)
  rw [←eq.1,eq.2]
  exact atTarget ..
#print axioms coldTicket
#print axioms actualDemand
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial Reentry.Partial.Flex
variable {H : Ticket → Prop} {t : ℕ} {p : Fin 44}

theorem billEq (r t : ℕ) :
    (1:ℚ)/2^(min 11 (t-r)) = (2:ℚ)^(11-(t-r))/2048 := by
  have g : (2:ℚ)^(min 11 (t-r)) * 2^(11-(t-r)) = 2048 := by
    rw [←pow_add,show min 11 (t-r)+(11-(t-r))=11 by omega]
    norm_num
  field_simp
  linear_combination -g

theorem freshInput (a : Fin n) (lo : 32 ≤ j) (hi : j ≤ 35) (U : Finset Ticket)
    (sub : U ⊆ batchOf (v.H a))
    (off : ∀ y ∈ U, (Event.path k y).site 36 ≠ (Event.path k x).site 36) :
    Input (Event.path k) (Event.path k x) U .pending
      (fun b => if b then ((batchOf (v.H a)).card:ℚ)*ratePer v a
                 else ((batchOf (v.H a)).card:ℚ)) := by
  refine coldTicket (freeFresh v a) _ (rateNN v a) _ sub off ?_
  intro y hy t req
  let X := fun _ : Fin n => y
  rw [billEq]
  rcases actualDemand hi a X req with rfl|u
  · have st := beginsUpper v a
    refine ⟨by omega,div_le_div_of_nonneg_right (le_trans ?_ (le_max_right _ _)) (by norm_num)⟩
    unfold guardUnits
    rw [max_eq_right (by omega : 7≤44-begins v a)]
  have cy := insideTicket sub hy
  rw [takeTicket] at cy
  exact billed v a X cy lo (by omega) t u

theorem noDouble {z : ℕ} {g i : ℕ} (y : Ticket) (lo : 32 ≤ p.val) (hi : p.val ≤ 35)
    (early : g ≤ 8) (limit : z < 2^g) (far : z=0 → i=0)
    (first : (firstFrame k x p.val).atSite g ((Event.path k y).site (p.val+1+g))
      (↑(1024+z : ℕ)))
    (demand : Demand8 (Event.path k x) t ((Event.path k y).site t)) :
    p.val+1+farAge p i ≤ t := by
  have age : p.val+1 ≤ t := by
    rcases demand with q|⟨q,_⟩|⟨_,d,l,_,r,_,_,q⟩
    · omega
    · omega
    simp only [Reentry.Partial.letter,Prod.mk.injEq] at q;omega
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le age
  by_contra! bad
  unfold farAge at bad
  have sep : d < 9 ∨ (d < 10 ∧ z ≠ 0) := by split at bad <;> omega
  rcases demand with q|⟨_,_,b,q⟩|⟨_,l,m,_,u,ul,uh,q⟩
  · omega
  · obtain ⟨a,r,s,f⟩ := sourceCone (a:=Event.path k y) (g:=d) (anchor k x p.val) b q
    exact limit.ne (separate first limit.le early f r s sep).2.1
  simp only [Reentry.Partial.letter,Prod.mk.injEq] at q
  have q1 : p.val+1+(36+l.val-(p.val+1))=36+l.val := by omega
  have w : (siblingFrame (Event.path k x) (p.val+1+(36+l.val-(p.val+1)))).atSite m
         ((Event.path k y).site (p.val+1+d)) (1024+u) := by
    rw [q1,q.2]
    exact atTarget ..
  obtain ⟨a,r,s,f⟩ := lateCone (anchor k x p.val) _ _ u _ w ul (by have := size_pos m;omega)
  rw [show 36+l.val-(p.val+1)+1+m=d by omega] at r s f
  exact limit.ne (separate first limit.le early f r s sep).2.1

theorem markerInput {z g i : ℕ} (lo : 32 ≤ p.val) (hi : p.val ≤ 35)
    (early : g ≤ 8) (limit : z < 2^g) (far : z=0 → i=0)
    (free : Exposed k (p.val+1+g) H) (U : Finset Ticket) (sub : U ⊆ batchOf H)
    (first : ∀ y ∈ U, (firstFrame k x p.val).atSite g ((Event.path k y).site (p.val+1+g))
      (↑(1024+z : ℕ))) :
    Input (Event.path k) (Event.path k x) U .pending
      (fun b => if b then ((batchOf H).card:ℚ)*(1/2^(farAge p i-g))
                 else ((batchOf H).card:ℚ)) := by
  refine coldTicket free _ (by positivity) _ sub ?_ ?_
  · intro y hy same
    have small : (z:ℤ)<size g := by unfold size;exact_mod_cast limit
    have atM : markAt (Event.path k y) (Event.path k x) p.val g z := by
      refine ⟨by omega,small.le,?_⟩
      have e := first y hy
      push_cast at e
      exact e
    rw [show 36=p.val+1+(36-(p.val+1)) by omega] at same
    exact small.ne (returnCenter atM (by omega) (by omega) same).2
  intro y hy t req
  have bound := noDouble y lo hi early limit far (first y hy) req
  have u : 8 ≤ farAge p i ∧ farAge p i ≤ 10 := by unfold farAge;split_ifs <;>omega
  refine ⟨by omega,div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_⟩
  exact pow_le_pow_right₀ (by norm_num) (by omega)
#print axioms freshInput
#print axioms markerInput
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
