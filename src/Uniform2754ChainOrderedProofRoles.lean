import Uniform2754ChainOrderedProofSim
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 240000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial PhysicalRanks Reentry.Paired
variable {I : Type} [Fintype I] [DecidableEq I] {P : I → Path} {Q : Option I → Path} {p : Fin 44}

theorem avgPad {A B C : Type} [Fintype A] [Fintype B] [Fintype C] [Nonempty B]
    (e : A × B ≃ C) (f : A → ℚ) (g : C → ℚ)
    (h : ∀ a, f a.1 ≤ g (e a)) : avg f ≤ avg g := by
  rw [avgExtra (B:=B) f,avgCongr e.symm g]
  exact avgMono h

theorem indicMono {A B : Prop} (h : A → B) : Masks.ind A ≤ Masks.ind B := by
  unfold Masks.ind
  split_ifs <;> try norm_num
  tauto

theorem avgCopy (small : p.val < 36) (c : Equiv.Perm (Option I))
    (r : Fin 11 → Equiv.Perm (Option I))
    (ends : ∀ i, (P i).site 44 = (Q (c (some i))).site 44)
    (hits : ∀ i t, p.val < t → t < 44 → inside (firstFrame k x p.val) (t-p.val) (nextSite (P i) t) →
      ∃ j, nextSite (P i) t = nextSite (Q j) t)
    (rank : ∀ i t, p.val < t → (u : t < 44) → nextSite (P i) t = Sibling (Event.path k x) t →
      nextSite (Q (r ⟨t/4,by omega⟩ (some i))) t = Sibling (Event.path k x) t) :
    avg (finalMean (Event.path k x) P) ≤ avg (finalMean (Event.path k x) Q) := by
  letI : Nonempty Vector11 := ⟨fun i => ⟨0,(Paths.limits i.val).1⟩⟩
  refine avgPad (rankEquiv r) _ _ ?_
  intro a
  unfold finalMean
  refine avgPad (columnEquiv c) _ _ ?_
  intro d
  apply avgMono
  intro b
  have cp := finalCopy (P:=P) (Q:=Q) (k:=k) (x:=x) small d.1 (columnEquiv c d)
    (fun i => ⟨c (some i),ends i,by simp [columnEquiv]⟩)
    hits a.1 (rankEquiv r a) rfl (fun i t z u e =>
      ⟨_,rank i t z u e,rank_eq r a i t (by omega)⟩) b
  exact indicMono cp
#print axioms avgCopy
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 240000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial PhysicalRanks Reentry.Paired
variable {I : Type} [DecidableEq I] {P : I → Path} {p : Fin 44} {g : ℕ}
def reroute (i : I) (old : Bool) : Equiv.Perm (Option I) :=
  if old then Equiv.refl _ else Equiv.swap (some i) none

theorem routeSelf (i : I) (old : Bool) :
    reroute i old (some i) = if old then some i else none := by
  cases old <;> simp [reroute]

theorem routeOther {i j : I} (ne : j ≠ i) (old : Bool) :
    reroute i old (some j) = some j := by
  cases old <;> simp [reroute,Equiv.swap_apply_def,ne]

def splitPair (P : I → Path) (i : I) (A : Bool → Path) : Option I → Path
  | none => A false
  | some j => if j=i then A true else P j

theorem readSelf (i : I) (A : Bool → Path) (old : Bool) :
    splitPair P i A (reroute i old (some i)) = A old := by
  cases old <;> simp [routeSelf,splitPair]

theorem readOther {i j : I} (ne : j ≠ i) (A : Bool → Path) (old : Bool) :
    splitPair P i A (reroute i old (some j)) = P j := by
  simp [routeOther ne,splitPair,ne]

def routeWord (w a : Path) (t : ℕ) (old : Bool) (b : Fin 11) : Bool :=
  if t/4=b.val ∧ nextSite a t = Sibling w t then false else old

theorem physicalMean [Fintype I] (i : I) (z : Ticket × Ticket) (u : g ≤ 8)
    (small : p.val < 36) (pre : p.val+1+g < 44)
    (start : (firstFrame k x p.val).atSite g ((Event.path k z.1).site (p.val+1+g)) (1024+size g))
    (first : P i = Event.path k z.1) :
    avg (finalMean (Event.path k x) P) ≤
      avg (finalMean (Event.path k x) (splitPair P i (afterPair k x p g z))) := by
  let old := outwardBit k x p g z.1
  let s := p.val+1+g
  refine avgCopy (P:=P) (Q:=splitPair P i (afterPair k x p g z)) (k:=k) (x:=x) small (reroute i old)
    (fun b => reroute i (routeWord (Event.path k x) (Event.path k z.1) s old b)) ?_ ?_ ?_
  · intro j
    by_cases e : j=i
    · subst j
      rw [readSelf,first]
      exact ((congrArg (fun a : Path => a.site 44) (selectedBranch z)).trans
        (linked z start pre (by decide))).symm
    rw [readOther e]
  · intro j t lo hi hit
    by_cases e : j=i
    · subst j
      rw [first] at hit ⊢
      obtain ⟨_,q⟩ := pairSend z u pre start lo (by omega) hit
      exact ⟨reroute i (if t=s then false else old) (some i),by rw [readSelf];exact q⟩
    exact ⟨some j,by simp [splitPair,e]⟩
  intro j t lo hi hit
  by_cases e : j=i
  · subst j
    rw [first] at hit
    rw [readSelf]
    have ih := inCone (k:=k) (x:=x) lo
    rw [← hit] at ih
    obtain ⟨late,q⟩ := pairSend z u pre start lo (by omega) ih
    have sel : routeWord (Event.path k x) (Event.path k z.1) s old ⟨t/4,by omega⟩ =
        (if t=s then false else old) := by
      unfold routeWord
      by_cases same : t=s
      · subst t
        rw [if_pos ⟨rfl,hit⟩,if_pos rfl]
      rw [if_neg same]
      refine if_neg ?_
      rintro ⟨r,h⟩
      change s/4=t/4 at r
      exact sendOnce (notCenterAtSwitch u start) h (by unfold s at *;omega)
        (by unfold s at *;omega) hit
    rw [sel]
    exact q.symm.trans hit
  rw [readOther e];exact hit
#print axioms physicalMean
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 240000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

variable {X I : Type} [DecidableEq I] [Fintype I]

def padFun (i : I) (T : X × X → X × X) (a : (I → X) × X) : Option I → X
  | none => (T (a.1 i,a.2)).1
  | some j => if j=i then (T (a.1 i,a.2)).2 else a.1 j

def padSet (U : I → Finset X) (i : I) : Option I → Finset X
  | none => U i
  | some j => U j

theorem padSum (U : I → Finset X) (i : I) (T : X × X → X × X)
    (closed : ∀ z ∈ U i ×ˢ U i, T z ∈ U i ×ˢ U i)
    (inv : ∀ z, T (T z) = z)
    (F : (Option I → X) → ℚ) :
    (∑ z ∈ Fintype.piFinset U ×ˢ U i, F (padFun i T z)) =
      ∑ a ∈ Fintype.piFinset (padSet U i), F a := by
  refine sum_bij (fun z _ => padFun i T z) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro z hz
    obtain ⟨h,k⟩ := mem_product.mp hz
    have m := Fintype.mem_piFinset.mp h
    have e := mem_product.mp (closed (z.1 i,z.2) (mem_product.mpr ⟨m i,k⟩))
    refine Fintype.mem_piFinset.mpr ?_
    rintro (_|j)
    · exact e.1
    by_cases p : j=i
    · subst j;simpa only [padFun,padSet,if_pos rfl,if_true] using e.2
    simpa only [padFun,padSet,if_neg p] using m j
  · intro z _ y _ eq
    have q : T (z.1 i,z.2) = T (y.1 i,y.2) := Prod.ext (congrFun eq none)
      (by simpa only [padFun,if_pos rfl,if_true] using congrFun eq (some i))
    have r := (inv _).symm.trans ((congrArg T q).trans (inv _))
    refine Prod.ext (funext fun j => ?_) (congrArg (Prod.snd : X × X → X) r)
    by_cases h : j=i
    · subst j;exact congrArg Prod.fst r
    simpa only [padFun,if_neg h] using congrFun eq (some j)
  intro a ha
  have m := Fintype.mem_piFinset.mp ha
  let z := T (a none,a (some i))
  have e : z ∈ U i ×ˢ U i := closed _ (mem_product.mpr ⟨m none,m (some i)⟩)
  let b (j : I) := if j=i then z.1 else a (some j)
  have r : T (b i,z.2) = (a none,a (some i)) := by
    simp only [b,if_pos rfl,Prod.mk.eta];exact inv _
  refine ⟨(b,z.2),mem_product.mpr ⟨Fintype.mem_piFinset.mpr ?_,(mem_product.mp e).2⟩,?_⟩
  · intro j
    by_cases h : j=i
    · subst j;simpa only [b,if_pos rfl,if_true] using (mem_product.mp e).1
    simpa only [b,if_neg h,padSet] using m (some j)
  funext j
  cases j with
  | none => exact congrArg Prod.fst r
  | some j =>
    by_cases h : j=i
    · subst j;simpa only [padFun,if_pos rfl,if_true] using congrArg Prod.snd r
    simp [padFun,b,h]
#print axioms padSum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 240000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial Reentry.Partial.Flex
variable {p : Fin 44} {a : Path} {g t : ℕ} {H : Ticket → Prop}
theorem carrierDemand (lo : 32 ≤ p.val) (hi : p.val ≤ 35)
    (at0 : (firstFrame k x p.val).atSite 0 (a.site (p.val+1)) 1)
    (demand : Demand8 (Event.path k x) t (a.site t)) :
    44 ≤ t := by
  have age : p.val+1 ≤ t := by
    rcases demand with q|⟨q,_⟩|⟨_,d,l,_,r,_,_,q⟩
    · omega
    · omega
    simp only [Reentry.Partial.letter,Prod.mk.injEq] at q;omega
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le age
  by_contra! bad
  have u := Nat.pow_le_pow_right (by decide : 0<2) (show d ≤ 10 by omega)
  change 2^d ≤ 1024 at u
  obtain ⟨z,low,hz,b⟩ := cone at0 d
  rw [pow_succ] at hz
  have impossible (y : ℕ) (yl : 2^d ≤ y) (yh : y ≤ 2^(d+1))
      (q : (firstFrame k x p.val).atSite d (a.site (p.val+1+d)) (↑(1024+y:ℕ))) : False :=
    by rw [pow_succ] at yh;exact different (by omega) (by omega) (b.symm.trans q)
  rcases demand with q|⟨_,_,r,q⟩|⟨_,l,m,_,z',zl,zh,q⟩
  · omega
  · obtain ⟨y,r,s,f⟩ := sourceCone (a:=a) (g:=d) (anchor k x p.val) r q
    exact impossible y r s f
  simp only [Reentry.Partial.letter,Prod.mk.injEq] at q
  have q1 : p.val+1+(36+l.val-(p.val+1))=36+l.val := by omega
  have w : (siblingFrame (Event.path k x) (p.val+1+(36+l.val-(p.val+1)))).atSite m
         (a.site (p.val+1+d)) (1024+z') := by
    rw [q1,q.2]
    exact atTarget ..
  obtain ⟨y,r,s,f⟩ := lateCone (anchor k x p.val) _ _ z' _ w zl (by have := size_pos m;omega)
  rw [show 36+l.val-(p.val+1)+1+m=d by omega] at r s f
  exact impossible y r s f

#print axioms carrierDemand
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 240000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial Reentry.Partial.Flex
variable {p : Fin 44} {g : ℕ} {H : Ticket → Prop}

theorem sparseCarry (free : Exposed k (p.val+1+g) H) :
    Sparse (carry k x p g) blank (batchOf H) (p.val+1+g) ((batchOf H).card:ℚ) := by
  intro V sub e
  apply sparsity free V sub
  intro a ha b hb
  refine ⟨rfl,fun i l h => ?_⟩
  have eq := (e a ha b hb).2 i l h
  rw [carryDir _ _ _ _ _ l,carryDir _ _ _ _ _ l] at eq
  change Event.turn a i=Event.turn b i
  split at eq
  · simpa using eq
  exact eq

theorem carrySlice (lo : 32 ≤ p.val) (free : Exposed k (p.val+1+g) H) (early : p.val+1+g ≤ 36)
    (V : Finset Ticket) (sub : V ⊆ batchOf H)
    (fixed : ∀ a ∈ V, ∀ b ∈ V, (carry k x p g a).site 36=(carry k x p g b).site 36) :
    Sparse (carry k x p g) blank V 36 (((batchOf H).card:ℚ)*(1/2^(36-(p.val+1+g)))) := by
  refine fixedLater (sparseCarry free) sub early (by decide) ?_ ?_ fixed
  · omega
  intro a _ b _
  have site (y : Ticket) : (firstFrame k x p.val).atSite g
      ((carry k x p g y).site (p.val+1+g)) (size g - Bool.toNat false) :=
    walking (j:=p.val) (k:=k) (x:=x) (Event.path k y) false
      (!((firstFrame k x p.val).turnBit (Event.turn y (p.val+1+g)))) (le_refl g)
  exact samePoint (site a) (site b)

set_option maxHeartbeats 1100000 in
theorem carryOff (lo : 32 ≤ p.val) (hi : p.val ≤ 35) {M : ℚ}
    (V : Finset Ticket) (sp : Sparse (carry k x p g) blank V 36 M)
    (fixed : ∀ a ∈ V, ∀ b ∈ V, (carry k x p g a).site 36=(carry k x p g b).site 36)
    (off : ∀ a ∈ V, (carry k x p g a).site 36 ≠ (Event.path k x).site 36) :
    Input (carry k x p g) (Event.path k x) V .pending
       (fun b => if b then M*(1/2^8) else M) := by
  have nn := (Nat.cast_nonneg _).trans (sparseCount sp)
  apply Cold8.input _ (sparseCount sp)
  refine ⟨mul_nonneg nn (by positivity),off,?_⟩
  intro t s req T hs same
  rcases T.eq_empty_or_nonempty with rfl|⟨y,hy⟩
  · intro W e _
    rw [subset_empty.mp e,card_empty,Nat.cast_zero,zero_mul]
    exact mul_nonneg nn (by positivity)
  have endt : t ≤ 44 := by rcases req with rfl|⟨_,q,_⟩|⟨q,_⟩ <;> omega
  have st : (firstFrame k x p.val).atSite 0 ((carry k x p g y).site (p.val+1)) 1 := by
    simpa only [carry,Nat.add_zero,size,pow_zero,Bool.toNat_false,Nat.cast_zero,sub_zero]
      using walking (j:=p.val) (k:=k) (x:=x) (Event.path k y) false
        (!((firstFrame k x p.val).turnBit (Event.turn y (p.val+1+g)))) (Nat.zero_le g)
  have age := carrierDemand lo hi st (t:=t) (by rw [same y hy];exact req)
  have et : t=44 := by omega
  subst t
  simpa only [show 44-36=8 by decide] using fixedLater (t:=44) sp hs (by decide) le_rfl (by decide) fixed
    (fun a ha b hb => (same a ha).trans (same b hb).symm)
#print axioms carryOff
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
