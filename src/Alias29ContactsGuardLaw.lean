import Alias29ContactsOwnerSum
import Alias29ContactsFactors
import Alias29GuardObservation
namespace Short2755.Primary.RootGame.Alias29.Reentry
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
section
open Finset PhysicalRanks
open scoped Classical
def actualProb (l z h : ℕ) := fun i : Fin (Saturate.tickets l z h).length =>
  Saturate.prob ((Saturate.tickets l z h).get i)

def actualSchedule (l z h : ℕ) (hh : h ≤ z) :
    Saturate.Schedule (actualProb l z h) where
  l := l
  z := z
  h := h
  quiet := 0
  cap := hh
  entries := by
    let t := Saturate.tickets l z h
    have p : (univ : Finset (Fin t.length)).toList.Perm (List.finRange t.length) := by
      rw [←List.toFinset_finRange];exact List.toFinset_toList (List.nodup_finRange _)
    refine (p.map (actualProb l z h)).trans (List.Perm.of_eq ?_)
    change ((List.finRange t.length).map (Saturate.prob ∘ t.get)) = t.map Saturate.prob
    rw [←List.map_map,List.map_get_finRange]

def guardPoly (k l z h : ℕ) (c : HitKey) :=
  PhysicalRanks.price c 1 0 ^ k * PhysicalRanks.price c 0 (1/2048) ^ l *
  PhysicalRanks.price c 0 (1/512) ^ (z-h) * PhysicalRanks.price c 0 (1/256) ^ h

theorem ticketFactor (k l z h : ℕ) (c : HitKey) :
    PhysicalRanks.factor (PhysicalRanks.centered (Fin k) _) (PhysicalRanks.edge (Fin k) (actualProb l z h)) c =
      guardPoly k l z h c := by
  rw [PhysicalRanks.factor,Fintype.prod_sum_type]
  simp only [PhysicalRanks.centered,PhysicalRanks.edge,Sum.elim_inl,Sum.elim_inr,prod_const,card_univ,Fintype.card_fin]
  let t := Saturate.tickets l z h
  let f (a : ℕ) := PhysicalRanks.price c 0 (Saturate.prob a/6)
  have e : (∏ i : Fin t.length, f (t.get i)) = (t.map f).prod := by
    rw [←List.toFinset_finRange,List.prod_toFinset _ (List.nodup_finRange _)]
    change ((List.finRange t.length).map (f ∘ t.get)).prod = _
    rw [← List.map_map,List.map_get_finRange]
  change _ * (∏ i : Fin t.length, f (t.get i)) = _
  rw [e,guardPoly]
  simp only [t,Saturate.tickets,List.map_append,List.prod_append,List.map_replicate,
    List.prod_replicate,f,Saturate.prob]
  norm_num [mul_assoc]

variable {H : Type} [Fintype H] [DecidableEq H] {g : H → Stage} (o : Overlay 11 g)
def guardMass (j : H) := Stage.tail (o.bin j) (o.tagAt j)
def liveMass (g : H → Stage) (j : H) := ((g j).live.toNat:ℚ)
def pastCount (q : ℕ) (s : Count) := q-s.k-s.x-s.y-s.z

theorem projectedFactor (c : HitKey) :
    PhysicalRanks.factor (liveMass g) (guardMass o) c =
      guardPoly o.count.k (pastCount (Fintype.card H) o.count) o.count.z o.count.tz c := by
  have p (j : H) :
      PhysicalRanks.price c (liveMass g j) (guardMass o j) =
        Frame.cell (centers g) (PhysicalRanks.price c 1 0) j *
        Frame.cell (Frame.older o) (PhysicalRanks.price c 0 (1/2048)) j *
        Frame.cell (o.z \ o.tag) (PhysicalRanks.price c 0 (1/512)) j *
        Frame.cell o.tag (PhysicalRanks.price c 0 (1/256)) j := by
    have a := Stage.atZero (o.past j)
    simp only [Frame.cell,centers,Frame.olderEq,liveMass,guardMass,mem_filter,mem_univ,
      true_and,mem_sdiff,Overlay.bin,Overlay.tagAt]
    by_cases h : j ∈ o.z
    · have k := o.older j h
      have l : (g j).live=false := Bool.eq_false_iff.mpr fun e => by have := a.mpr e;omega
      by_cases t : j ∈ o.tag <;> simp [h,l,t,Stage.tail]
    have v : j ∉ o.tag := fun q => h (o.member q)
    have m : (g j).age 11 ≠ 3 := fun q => h (o.recent (by simp [group,q]))
    have r : (g j).age 11=0 ∨ (g j).age 11=1 ∨ (g j).age 11=2 ∨ 4 ≤ (g j).age 11 := by omega
    have q : PhysicalRanks.price c 0 0 = 1 := by simp [PhysicalRanks.price]
    rcases r with r|r|r|r
    · simp [a.mp r,h,v,Stage.tail,r]
    all_goals
      have l : (g j).live=false := Bool.eq_false_iff.mpr fun e => by have := a.mpr e;omega
      simp [h,v,l,Stage.tail,show (g j).age 11 ≠ 0 by omega]
      split_ifs <;> first | omega | simp_all
  rw [PhysicalRanks.factor]
  simp_rw [p,prod_mul_distrib,Frame.prodCell]
  rw [card_sdiff_of_subset o.member,Frame.olderCard]
  rfl

def quoteRate (q : ℕ) (s : Count) (sq : Bool) :=
  let l := pastCount q s
  (Saturate.amount s.k l s.z s.tz sq:ℚ) / (Saturate.denom*2048^(l+s.z))

theorem caps :
    packedOne (liveMass g) (guardMass o) ≤ quoteRate (Fintype.card H) o.count false ∧
    packedPair (liveMass g) (guardMass o) ≤ quoteRate (Fintype.card H) o.count true := by
  let k := o.count.k
  let l := pastCount (Fintype.card H) o.count
  let z := o.count.z
  let h := o.count.tz
  have a := Saturate.pair (actualSchedule l z h (card_le_card o.member)) (Fin k)
  rw [Fintype.card_fin] at a
  have e : PhysicalRanks.factor (liveMass g) (guardMass o) =
      PhysicalRanks.factor (PhysicalRanks.centered (Fin k) _) (PhysicalRanks.edge (Fin k)
        (actualProb l z h)) := by
    funext c
    rw [projectedFactor,ticketFactor]
  rw [packedOne,packedPair,e]
  exact a

theorem validMass (j : H) : liveMass g j + 6 * guardMass o j ≤ 1 := by
  by_cases h : (g j).live=true
  · have k := (Stage.atZero (o.past j)).mpr h
    have a : j ∉ o.z := fun r => by have := o.older j r;omega
    norm_num [liveMass,guardMass,Overlay.bin,a,h,k,Stage.tail]
  have a := Bool.eq_false_iff.mpr h
  simp only [liveMass,guardMass,a,Stage.tail]
  split_ifs <;> norm_num

theorem terminalBounds {X : Type} {u : ℕ} {p : X → Contacts.Path} {key : X → Fin u}
    {w : Contacts.Path} {S : H → Finset X} {M : H → ℚ} (hu : Width u)
    (hw : (w.site 0).val < u) (old : ∀ j, History p key w (S j) 11 (M j) (g j)) (j : H) :
    Bounds (w.site 44) (distribution p (S j) (M j) (w.site 44)) (liveMass g j) (guardMass o j) := by
  have a := (terminalLaw hu hw (old j)).1
  exact ⟨a.pos,a.total,a.center,fun s hs => (a.other s hs).trans (o.endpoint j),validMass o j⟩
#print axioms terminalBounds
#print axioms caps
end

open Finset Contacts PhysicalRanks
open scoped Classical
variable {H X : Type} [Fintype H] [DecidableEq H] [DecidableEq X]
def couple : (H → Site) × (H → Column) ≃ Sample H where
  toFun x j := (x.1 j,x.2 j)
  invFun y := (fun j => (y j).1,fun j => (y j).2)
  left_inv _ := rfl
  right_inv _ := rfl
def momentAt (x : Site) (e : H → Site) (d : ℕ) :=
  avg (fun c : H → Column => (PhysicalRanks.fraction x (couple (e,c)))^d)

theorem momentPositive (x : Site) (e : H → Site) (d : ℕ) : 0 ≤ momentAt x e d := by
  unfold momentAt avg
  exact div_nonneg (sum_nonneg (fun _ _ => pow_nonneg (fractionPos ..) _)) (by positivity)

theorem momentEq (x : Site) (w : H → Site → ℚ) (d : ℕ) :
    PhysicalRanks.moment x w d =
      ∑ e, (∏ j, w j (e j)) * momentAt x e d := by
  rw [PhysicalRanks.moment,Masks.average,←couple.sum_comp,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro e _
  rw [momentAt,avg,Fintype.card_fun,Nat.cast_pow,sum_div,mul_sum]
  apply sum_congr rfl
  intro c _
  change (∏ j, w j (e j) / (Fintype.card Column:ℚ)) *
    (PhysicalRanks.fraction x (couple (e,c)))^d = _
  rw [prod_div_distrib,prod_const,card_univ]
  ring

variable (p : X → Path)
def sitesOf (a : H → X) (j : H) := (p (a j)).site 44

theorem countProjection (S : H → Finset X) (V : (H → Site) → ℚ) :
    (∑ a ∈ Fintype.piFinset S, V (sitesOf p a)) =
    ∑ e, (∏ j, (countSite p (S j) (e j):ℚ))*V e := by
  rw [←sum_fiberwise (s:=Fintype.piFinset S) (g:=sitesOf p)]
  apply sum_congr rfl
  intro e _
  let t (j : H) := (S j).filter fun x => (p x).site 44=e j
  have f : (Fintype.piFinset S).filter (fun a => sitesOf p a=e) = Fintype.piFinset t := by
    ext a
    simp only [mem_filter,Fintype.mem_piFinset,t,sitesOf,funext_iff,forall_and]
  have d : (∏ j, (countSite p (S j) (e j):ℚ)) =
      ((Fintype.piFinset t).card:ℚ) := by rw [Fintype.card_piFinset,Nat.cast_prod];rfl
  rw [d,←f,←nsmul_eq_mul,←sum_const]
  exact sum_congr rfl fun a ha => congrArg V (mem_filter.mp ha).2

variable {u : ℕ} {S : H → Finset X} {key : X → Fin u} {w : Path}
  {g : H → Stage} {M : H → ℚ} (o : Overlay 11 g)
theorem boundedMoment (hu : Width u) (hw : (w.site 0).val < u)
    (old : ∀ j, History p key w (S j) 11 (M j) (g j)) (sq : Bool) :
    (∑ a ∈ Fintype.piFinset S, momentAt (w.site 44) (sitesOf p a) (if sq then 2 else 1)) ≤
      (∏ j, M j)*quoteRate (Fintype.card H) o.count sq := by
  let site := w.site 44
  let W := fun j => distribution p (S j) (M j) site
  have a := physicalPacked site W (liveMass g) (guardMass o) (terminalBounds o hu hw old)
  have b : PhysicalRanks.moment site W (if sq then 2 else 1) ≤
      quoteRate (Fintype.card H) o.count sq := by
    cases sq
    · exact a.1.trans (caps o).1
    exact a.2.trans (caps o).2
  have nz (j) := (Nat.cast_nonneg _).trans (totalHistory hu hw (old j))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left b (prod_nonneg fun j _ => nz j))
  rw [countProjection p S (fun e => momentAt (w.site 44) e (if sq then 2 else 1)),
    momentEq,mul_sum]
  apply sum_le_sum
  intro e _
  rw [←mul_assoc,←prod_mul_distrib]
  exact mul_le_mul_of_nonneg_right (prod_le_prod (fun _ _ => by positivity)
    (fun j _ => (terminalLaw hu hw (old j)).2 (e j))) (momentPositive ..)
#print axioms boundedMoment
end
end Short2755.Primary.RootGame.Alias29.Reentry
