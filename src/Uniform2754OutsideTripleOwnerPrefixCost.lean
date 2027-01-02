import Uniform2754OutsideTripleOverlapUnique
import Uniform2754OutsideTripleOwnerBook
import Uniform2754OutsideTripleInteriorTrafficRate
import Uniform2754OutsideTripleInteriorTable
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 24000
section
section
open Finset Contacts Batch Function
open _root_.Alias29.Digest (Ticket)
open scoped Classical
variable {n j : ℕ} {k : Fin 3} {a : Bucket n} {r : Ticket}

theorem tightBook (k : Fin 3) (r : Ticket) (hj : j ≤ 27) :
    ∃ C : Finset (Sheet n j), covers k r C ∧ ∀ s∈C,s.D.Tight j s.T := by
  let X := {a : Bucket n // deepAt j k n a r}
  have one (x : X) : ∃ s : Sheet n j,s.D.along k r x.val ∧
      (∀ t∈s.T, repair t k n x.val r) ∧ s.D.Tight j s.T := by
    obtain ⟨D,T,h,u,v,w,l,d,_⟩ := Traffic.tightCover hj x.property
    exact ⟨⟨D,T,h,u,w.coverSlot⟩,⟨l,d⟩,v,w⟩
  choose f ok using one
  refine ⟨univ.image f,?_,?_⟩
  · intro a ha
    exact ⟨f ⟨a,ha⟩,mem_image_of_mem f (mem_univ _),(ok ⟨a,ha⟩).1,(ok ⟨a,ha⟩).2.1⟩
  intro s hs
  obtain ⟨x,_,rfl⟩ := mem_image.mp hs
  exact (ok x).2.2

namespace Sheet

def assign (s : Sheet n j) (u : Fin j) : Option (Fin n) :=
  if h : ∃ i,u.val ∈ s.D.times i then some (Classical.choose h) else none

theorem some_iff (s : Sheet n j) (u : Fin j) (i : Fin n) :
    s.assign u = some i ↔ u.val ∈ s.D.times i := by
  unfold assign
  split
  · rename_i h
    have m := Classical.choose_spec h
    rw [Option.some.injEq]
    refine ⟨fun eq => eq ▸ m,fun hi => ?_⟩
    exact card_le_one.mp (s.D.single u.val) _ (mem_filter.mpr ⟨mem_univ _,m⟩)
      i (mem_filter.mpr ⟨mem_univ _,hi⟩)
  rename_i h
  simp [show u.val ∉ s.D.times i from fun e => h ⟨i,e⟩]

theorem none_iff (s : Sheet n j) (hs : s.D.Tight j s.T) (u : Fin j) :
    s.assign u = none ↔ u.val ∈ s.T := by
  constructor
  · intro eq
    rcases s.complete u.val u.isLt with h|⟨i,e⟩
    · exact h
    exact False.elim (by have g := (s.some_iff u i).mpr e; rw [eq] at g; contradiction)
  intro m
  unfold assign
  split
  · rename_i h
    obtain ⟨i,hi⟩ := h
    exact False.elim (hs.free i u.val hi m)
  rfl

private theorem sorted_eq {T U : List ℕ} (ht : T.Pairwise (· > ·))
    (hu : U.Pairwise (· > ·)) (eq : ∀ t,t ∈ T ↔ t ∈ U) : T=U := by
  induction T generalizing U with
  | nil =>
    cases U with
    | nil => rfl
    | cons u us => have := eq u; simp at this
  | cons t ts ih =>
    cases U with
    | nil => have := eq t; simp at this
    | cons u us =>
      obtain ⟨a,b⟩ := List.pairwise_cons.mp ht
      obtain ⟨c,d⟩ := List.pairwise_cons.mp hu
      have e : t=u := by
        rcases List.mem_cons.mp ((eq t).mp List.mem_cons_self) with e|e
        · exact e
        rcases List.mem_cons.mp ((eq u).mpr List.mem_cons_self) with g|g
        · exact g.symm
        exact False.elim ((c t e).not_ge (a u g).le)
      subst u
      congr 1
      apply ih b d
      intro l
      by_cases h : l=t
      · subst l
        have f : t∉ts := fun ht => lt_irrefl _ (a t ht)
        have g : t∉us := fun hu => lt_irrefl _ (c t hu)
        simp [f,g]
      simpa only [List.mem_cons,h,false_or] using eq l

theorem assign_inj {s q : Sheet n j} (hs : s.D.Tight j s.T) (hq : q.D.Tight j q.T)
    (ls : s.D.Live k r a) (lq : q.D.Live k r a) (eq : s.assign = q.assign) : s=q := by
  have times : s.D.times = q.D.times := by
    funext i
    ext u
    by_cases hu : u<j
    · exact (s.some_iff ⟨u,hu⟩ i).symm.trans (by rw [eq]; exact q.some_iff _ i)
    exact iff_of_false (fun e => hu (hs.limitSlot i u e)) (fun e => hu (hq.limitSlot i u e))
  have ds := hs.unique hq ls lq times
  have ts : s.T = q.T := by
    apply sorted_eq s.sorted q.sorted
    intro u
    by_cases hu : u<j
    · exact (s.none_iff hs ⟨u,hu⟩).symm.trans (by rw [eq]; exact q.none_iff hq _)
    exact iff_of_false (fun e => hu (s.pre u e)) (fun e => hu (q.pre u e))
  rcases s with ⟨D,T,_,_,_⟩
  rcases q with ⟨E,U,_,_,_⟩
  change D=E at ds
  change T=U at ts
  subst E U
  rfl

#print axioms assign_inj
#print axioms tightBook
end Sheet
end

open Finset Contacts Batch Tensor Function Window
open _root_.Alias29.Digest (Ticket)
open scoped Classical
variable {n j : ℕ} {k : Fin 3} {r : Ticket} {a : Bucket n}

def chargeAt (k : Fin 3) (r : Ticket) (a : Bucket n) (t : ℕ) : Option (Fin n) → ℚ
  | none => 1/512 + (univ.filter (Used (Event.tapes k a) (Event.path k r) (t+1))).card * Schedule.grant n
  | some i => Masks.ind (DirectBy k t r (a i))

theorem chargeNN (t : ℕ) (i : Option (Fin n)) : 0 ≤ chargeAt k r a t i := by
  cases i with
  | none => exact add_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (Schedule.grantNN _))
  | some => exact indNN _

def multiplier (j : ℕ) (k : Fin 3) (r : Ticket) (a : Bucket n) :=
  ∏ t : Fin j, ∑ i,chargeAt k r a t.val i

private theorem orderedProd (T : List ℕ) (f : ℕ → ℚ) (h : T.Pairwise (· > ·)) :
    (T.map f).prod = ∏ t ∈ T.toFinset, f t := by
  induction T with
  | nil => simp
  | cons t T ih =>
    obtain ⟨p,q⟩ := List.pairwise_cons.mp h
    have ne : t ∉ T.toFinset := fun e => lt_irrefl t (p t (List.mem_toFinset.mp e))
    rw [List.map_cons,List.prod_cons,List.toFinset_cons,prod_insert ne,ih q]

theorem Sheet.charge (s : Sheet n j) (ok : s.D.Tight j s.T) (h : s.D.along k r a) :
    s.D.factor s.T ≤ ∏ t : Fin j, chargeAt k r a t.val (s.assign t) := by
  let Z := univ.filter fun t : Fin j => s.assign t = none
  have eq : s.D.factor s.T = ∏ t ∈ Z,s.D.toll t.val := by
    unfold Traffic.factor
    rw [orderedProd s.T _ s.sorted]
    symm
    refine prod_bij (fun t _ => t.val) ?_ ?_ ?_ ?_
    · intro t ht
      exact List.mem_toFinset.mpr ((s.none_iff ok t).mp (mem_filter.mp ht).2)
    · exact fun _ _ _ _ e => Fin.ext e
    · intro u hu
      have m := List.mem_toFinset.mp hu
      let t : Fin j := ⟨u,s.pre u m⟩
      exact ⟨t,mem_filter.mpr ⟨mem_univ _,(s.none_iff ok t).mpr m⟩,rfl⟩
    exact fun _ _ => rfl
  have drop : (∏ t ∈ Z, chargeAt k r a t.val (s.assign t)) =
      ∏ t : Fin j,chargeAt k r a t.val (s.assign t) := by
    apply prod_subset (subset_univ _)
    intro t _ ht
    cases e : s.assign t with
    | none => exact False.elim (ht (mem_filter.mpr ⟨mem_univ _,e⟩))
    | some i =>
      have z := h.2 i t.val ((s.some_iff t i).mp e)
      simp only [chargeAt,Masks.ind,if_pos z]
  rw [eq,←drop]
  apply prod_le_prod (fun t _ => s.D.tollNN t.val)
  intro t ht
  rw [(mem_filter.mp ht).2,chargeAt,Traffic.toll]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card (s.D.occupiedUsed h.1 _))) (Schedule.grantNN _))

theorem contract {C : Finset (Sheet n j)} (tight : ∀ s∈C,s.D.Tight j s.T) (a : Bucket n) :
    (∑ s∈C,s.D.factor s.T * s.D.weight k r a) ≤ multiplier j k r a := by
  let U := C.filter fun s => s.D.along k r a
  let F := fun (f : Fin j → Option (Fin n)) => ∏ t,chargeAt k r a t.val (f t)
  have inj : Set.InjOn Sheet.assign (U : Set (Sheet n j)) := by
    intro s hs q hq e
    obtain ⟨m,u⟩ := mem_filter.mp (show s ∈ U from hs)
    obtain ⟨l,v⟩ := mem_filter.mp (show q ∈ U from hq)
    exact Sheet.assign_inj (tight s m) (tight q l) u.1 v.1 e
  have e : (∑ s∈C,s.D.factor s.T * s.D.weight k r a) = ∑ s∈U,s.D.factor s.T := by
    unfold U
    rw [sum_filter]
    apply sum_congr rfl
    intro s _
    by_cases h : s.D.along k r a <;> simp [Traffic.weight,Masks.ind,h]
  rw [e]
  calc
    _ ≤ ∑ s∈U,F s.assign := sum_le_sum fun s hs =>
      s.charge (tight s (mem_filter.mp hs).1) (mem_filter.mp hs).2
    _ = ∑ f∈U.image Sheet.assign,F f := (sum_image inj).symm
    _ ≤ ∑ f,F f := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => prod_nonneg fun _ _ => chargeNN _ _)
    _ = multiplier j k r a := (Fintype.prod_sum (fun t : Fin j => chargeAt k r a t.val)).symm

#print axioms contract
end

open Finset Contacts Batch Tensor Function Window
open _root_.Alias29.Digest (Ticket)
open scoped Classical
variable {n j : ℕ} {k : Fin 3} {r : Ticket}

theorem priceSum {C : Finset (Sheet n j)} (tight : ∀ s∈C,s.D.Tight j s.T)
    (X : Bucket n → ℚ) (nn : ∀ a,0 ≤ X a) :
    (∑ s ∈ C,s.D.factor s.T * ∑ a,s.D.weight k r a * X a) ≤
      ∑ a,multiplier j k r a * X a := by
  simp_rw [mul_sum,←mul_assoc]
  rw [sum_comm]
  apply sum_le_sum
  intro a _
  rw [←sum_mul]
  exact mul_le_mul_of_nonneg_right (contract tight a) (nn a)

theorem orderSum (hj : j≤27) (hn : n≤28) (v : Names n) :
    (∑ a,Masks.ind (pins j k a r v)) ≤
      ∑ a,multiplier j k r a * booked k j r v a := by
  obtain ⟨C,ok,tight⟩ := tightBook (n:=n) k r hj
  exact (orders ok hj hn v).trans (priceSum tight _ fun _ => indNN _)

theorem residualSum (hj : j≤27) (hn : n≤28) :
    (∑ a,Masks.ind (rest j k n a r)) ≤
      Narrow.multiplier n j * ∑ a : Bucket n,multiplier j k r a * taken k r a := by
  obtain ⟨C,ok,tight⟩ := tightBook (n:=n) k r hj
  have each (s : Sheet n j) (hs : s ∈ C) :
      mass (s.D.weight k r) (fun a => rest j k n a r ∧ ∀ t∈s.T,repair t k n a r) ≤
      Narrow.multiplier n j * (s.D.factor s.T * ∑ a,s.D.weight k r a * taken k r a) := by
    have e := s.D.scheduledGroups _ (s.D.factorNN s.T) (s.D.supported k r) (tight s hs)
      (Narrow.checked n j) (s.D.bound (s.D.supported k r) s.T s.sorted s.pre hj hn) s.pre hj hn
    rw [Narrow.root,mul_left_comm] at e
    exact e
  refine (collectSheets ok _ (fun _ h => h.1)).trans ((sum_le_sum each).trans ?_)
  rw [←mul_sum]
  apply mul_le_mul_of_nonneg_left (priceSum tight _ fun _ => indNN _)
  rw [←Narrow.root]
  exact (Narrow.checked n j).nn _ _ _

def pinValue (j : ℕ) (k : Fin 3) (v : Names n) :=
  interiorMean k n fun r => ∑ a,multiplier j k r a * booked k j r v a

def guardValue (j : ℕ) (k : Fin 3) (n : ℕ) :=
  interiorMean k n fun r => ∑ a : Bucket n,multiplier j k r a * taken k r a

theorem pinValueBound (hj : j≤27) (hn : n≤28) (v : Names n) :
    pinCost j k v ≤ pinValue j k v := by
  have eq : pinCost j k v = interiorMean k n (fun r => ∑ a,Masks.ind (pins j k a r v)) := by
    simp only [pinCost,interiorMean,avg,←mul_sum,←sum_div]
    rw [sum_comm]
  rw [eq]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (avgMono fun _ => orderSum hj hn v) (Load.capPos _)) (Nat.cast_nonneg _)

theorem guardValueBound (hj : j≤27) (hn : n≤28) :
    occurrenceCost (rest j) k n ≤ Narrow.multiplier n j * guardValue j k n := by
  rw [interiorSwap]
  unfold guardValue interiorMean
  rw [←mul_div_assoc,mul_left_comm (Narrow.multiplier n j),←avgTimes (Narrow.multiplier n j)]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (avgMono fun r => ?_) (Load.capPos _)) (Nat.cast_nonneg _)
  simpa only [mass,Masks.ind] using residualSum (k:=k) (r:=r) hj hn

#print axioms pinValueBound
#print axioms guardValueBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior
