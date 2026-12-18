import Uniform2754ChainRimBuckets
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Assignment Signed
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000



abbrev PairList := List (Cost × Cost)

def advance (a : Cost) (p : ℕ → ℚ) (j : ℕ) := a.1 * p j + if j = 0 then 0 else a.2 * p (j-1)

def duplex : PairList → ℕ → ℕ → ℚ
  | [],s,j => if s=0 ∧ j=0 then 1 else 0
  | y::ys,s,j => advance y.1 (duplex ys s) j +
      if s=0 then 0 else advance y.2 (duplex ys (s-1)) j

variable {G : Type} [DecidableEq G]
def resolve (y : G → Cost × Cost) (B : Finset G) (i : G) :=
  if i ∈ B then (y i).2 else (y i).1

omit [DecidableEq G] in
theorem addAxis (U : Finset (Finset G)) (f : Finset G → Vectors)
    (a : Cost) (s j : ℕ) :
    (∑ B ∈ U,if B.card = s then coeff (a::f B) j else 0) =
      advance a (fun j => ∑ B ∈ U,if B.card = s then coeff (f B) j else 0) j := by
  unfold advance
  by_cases e : j=0
  · simp only [if_pos e,add_zero,mul_sum]
    apply sum_congr rfl
    intro B _
    simp only [coeff,if_pos e,add_zero,mul_ite,mul_zero]
  simp only [if_neg e,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro B _
  by_cases h : B.card=s <;> simp [coeff,h,e]

theorem duplexSum (y : G → Cost × Cost) (L : List G) (nd : L.Nodup) (s j : ℕ) :
    (∑ B ∈ L.toFinset.powerset,if B.card = s then coeff (L.map (resolve y B)) j else 0) =
      duplex (L.map y) s j := by
  induction L generalizing s j with
  | nil =>
    simp only [List.toFinset_nil,powerset_empty,sum_singleton,List.map_nil,coeff,duplex,card_empty]
    split_ifs <;> simp_all <;> omega
  | cons i L ih =>
    obtain ⟨notin,nd⟩ := List.nodup_cons.mp nd
    have out : i ∉ L.toFinset := by simpa using notin
    have avoid (B : Finset G) (m : B ∈ L.toFinset.powerset) : i ∉ B :=
      fun t => out (mem_powerset.mp m t)
    have ea (B : Finset G) (m : B ∈ L.toFinset.powerset) :
        (i::L).map (resolve y B) = (y i).1 :: L.map (resolve y B) := by
      rw [List.map_cons,show resolve y B i = _ from if_neg (avoid B m)]
    have eb (B : Finset G) :
        (i::L).map (resolve y (insert i B)) = (y i).2 :: L.map (resolve y B) := by
      rw [List.map_cons,show resolve y (insert i B) i = _ from if_pos (mem_insert_self ..)]
      congr 1
      apply List.map_congr_left
      intro t ht
      have e : t≠i := fun h => notin (h ▸ ht)
      simp [resolve,e]
    rw [List.toFinset_cons,Finset.sum_powerset_insert out,List.map_cons,duplex]
    congr 1
    · refine (sum_congr (show L.toFinset.powerset = _ from rfl) fun B h => congrArg
        (fun l => if B.card = s then coeff l j else 0) (ea B h)).trans ?_
      rw [addAxis]
      simp only [ih nd]
    by_cases z : s=0
    · rw [if_pos z]
      exact sum_eq_zero fun B h => if_neg (by rw [card_insert_of_notMem (avoid B h)];omega)
    rw [if_neg z]
    simp only [eb]
    refine (Finset.sum_congr rfl
      (fun B h => show (if (insert i B).card = s then coeff ((y i).2 :: L.map (resolve y B)) j else 0) =
        (if B.card = s-1 then coeff ((y i).2 :: L.map (resolve y B)) j else 0) by
        simp only [card_insert_of_notMem (avoid B h),show B.card+1=s ↔ B.card=s-1 by omega])).trans ?_
    rw [addAxis]
    simp only [ih nd]

theorem allDuplex [Fintype G] (y : G → Cost × Cost) (L : List G) (nd : L.Nodup)
    (full : L.toFinset = univ) (s j : ℕ) :
    (∑ B : Finset G,if B.card=s then coeff (L.map (resolve y B)) j else 0) =
      duplex (L.map y) s j := by
  have eq := duplexSum y L nd s j
  rwa [full,powerset_univ] at eq

#print axioms allDuplex
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Assignment Signed
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000




variable {T : Type}

/-- The result for fixed early degree, late degree, fresh count and
reuse count. It only depends on the occupancy classes and scalar fees. -/
def rowEval (d e s R r : ℕ) (cs : List Assignment.Block) (X : ℕ → Vectors)
    (c : ℕ) (A Y : ℕ → ℚ) :=
  let D := d+(e-s-r)
  ∑ h ∈ range (d+1),A h *
    (((h.choose r * (e-s).descFactorial r * D.factorial * R.descFactorial s : ℕ) : ℚ) *
      Assignment.aggregate cs (fun a k => if a=D then Assignment.dot e Y
        (Signed.mix (X k) (ChainRim.price c)) (h-r) else 0))

theorem aggregateSum (cs : List Assignment.Block) (S : Finset T) (F : T → Eval) :
    (∑ i ∈ S,Assignment.aggregate cs (F i)) = Assignment.aggregate cs (fun a k => ∑ i ∈ S,F i a k) := by
  induction cs generalizing F with
  | nil => rfl
  | cons t cs ih =>
    simp only [Assignment.aggregate,category]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [←mul_sum,←mul_sum,ih]

theorem dotSum (e : ℕ) (S : Finset T) (F : T → ℕ → ℚ) (g : ℕ → ℚ) (n : ℕ) :
    (∑ i ∈ S,Assignment.dot e (F i) g n) = Assignment.dot e (fun j => ∑ i ∈ S,F i j) g n := by
  simp only [Assignment.dot,sum_mul]
  exact sum_comm

theorem rowsSum (d e s R r : ℕ) (cs : List Assignment.Block) (X : ℕ → Vectors)
    (c : ℕ) (A : ℕ → ℚ) (S : Finset T) (F : T → ℕ → ℚ) :
    (∑ i ∈ S,rowEval d e s R r cs X c A (F i)) =
      rowEval d e s R r cs X c A (fun j => ∑ i ∈ S,F i j) := by
  unfold rowEval
  dsimp only
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [←mul_sum,←mul_sum,aggregateSum]
  congr 3
  funext a k
  split_ifs
  · exact dotSum _ _ _ _ _
  simp

theorem cellLinear (d e s R r : ℕ) (cs : List Assignment.Block) (X : ℕ → Vectors)
    (c : ℕ) (A Y : Vectors) (len : Y.length=e) :
    cell d e s R r cs A Y X c = rowEval d e s R r cs X c (coeff A) (coeff Y) := by
  simp only [cell,rowEval,entry,len]

#print axioms rowsSum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Assignment Signed
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000





variable {G : Type} [Fintype G] [DecidableEq G]

theorem across (d s R r : ℕ) (cs : List Assignment.Block) (X : ℕ → Vectors)
    (c : ℕ) (A : Vectors) (y : G → Cost × Cost) (M : List G)
    (nd : M.Nodup) (full : M.toFinset = univ) :
    (∑ B ∈ (univ.filter (fun B : Finset G => B.card=s)),
      cell d (Fintype.card G) s R r cs A (M.map (resolve y B)) X c) =
    rowEval d (Fintype.card G) s R r cs X c (coeff A) (duplex (M.map y) s) := by
  have len (B : Finset G) : (M.map (resolve y B)).length=Fintype.card G := by
    rw [List.length_map,←List.toFinset_card_of_nodup nd,full,card_univ]
  simp only [cellLinear _ _ _ _ _ _ _ _ A _ (len _)]
  have eq : (fun j => ∑ B ∈ univ.filter (fun B : Finset G => B.card = s),
      coeff (M.map (resolve y B)) j) = duplex (M.map y) s := by
    funext j
    rw [sum_filter]
    exact allDuplex _ _ nd full s j
  rw [rowsSum,eq]

def evaluate (d e N R n H c : ℕ) (cs : List Assignment.Block) (a : ℕ → ℚ) (y : ℕ → ℕ → ℚ) :=
  ∑ s ∈ range (e+1), ∑ r ∈ range (d+1),
    if feasible d e s N R r then
      rowEval d e s R r cs (fun k => sleepers (n-(d+e-r)) (H-k-s)) c a (y s)
    else 0

theorem collapse (d N R n H c : ℕ) (cs : List Assignment.Block)
    (A : Vectors) (y : G → Cost × Cost) (M : List G)
    (nd : M.Nodup) (full : M.toFinset = univ) :
    let e := Fintype.card G
    let P := fun (B : Finset G) r => cell d e B.card R r cs A (M.map (resolve y B))
      (fun k => sleepers (n-(d+e-r)) (H-k-B.card)) c
    (∑ i ∈ range 4,postedPart d e N R P i) =
      evaluate d e N R n H c cs (coeff A) (duplex (M.map y)) := by
  intro e P
  have within : ∀ B ∈ (univ : Finset (Finset G)),B.card ∈ range (e+1) :=
    fun B _ => mem_range.mpr (Nat.lt_succ_of_le (card_le_univ B))
  unfold postedPart evaluate
  rw [sum_comm,←sum_fiberwise_of_maps_to within]
  apply sum_congr rfl
  intro s _
  have eq (B : Finset G) (hb : B ∈ univ.filter (fun B : Finset G => B.card=s)) :
      (∑ i ∈ range 4,∑ r ∈ range (d+1),
         if feasible d e B.card N R r ∧ channel d e B.card=i then P B r else 0) =
      ∑ r ∈ range (d+1), if feasible d e s N R r then
        cell d e s R r cs A (M.map (resolve y B)) (fun k => sleepers (n-(d+e-r)) (H-k-s)) c
      else 0 := by
    have small : channel d e s ∈ range 4 := by
      rw [mem_range]; unfold channel;split_ifs <;> decide
    rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_
    simp only [P,(mem_filter.mp hb).2]
    by_cases h : feasible d e s N R r <;> simp [h,small]
  rw [sum_congr rfl eq,sum_comm]
  refine sum_congr rfl fun r _ => ?_
  by_cases h : feasible d e s N R r
  · simp only [if_pos h]
    exact across d s R r cs _ c A y M nd full
  simp [h]

#print axioms collapse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000


variable {H : Type} [Fintype H] [DecidableEq H]

open Signed
variable {g : H → Status} {r : H → Choice} {b : H → Run}
  {D : Type} [Fintype D] [DecidableEq D] {A Z : Chart}



structure Context where
  load : ℕ
  common : ℕ
  extra : ℕ
  dark : ℕ
  recent : ℕ
  active : ℕ
  radius : ℕ
  blocks : List Assignment.Block

def context (g : H → Status) (r : H → Choice) (b : H → Run) (w : ℕ)
    (cs : List Assignment.Block) : Context :=
  ⟨Fintype.card H,(Assignment.common r b).card,(Assignment.extra r b).card,
    Fintype.card (darkLabels g r b),∑ j,high g r b j,
    Fintype.card {j : H // BatchData.active g r b j},w,cs⟩

def endPair (radius k : ℕ) (C : Finset Wide.Ticket) :=
  (padded k (menu C lateUnit),padded k (fun b => ChainRim.fresh C radius b / 2048))

def endPairs (ctx : Context) (d : ℕ) (Z : Chart) (M : List Z.D) (i : Z.D) :=
  endPair ctx.radius (firstOr Z M i (lateK ctx.load d (Fintype.card Z.D))) (Z.menu i)

def canonical (ctx : Context) (A Z : Chart) (fees : D ⊕ A.D → Bool → ℚ)
    (L : List (D ⊕ A.D)) (M : List Z.D) :=
  let d := Fintype.card (D ⊕ A.D)
  let e := Fintype.card Z.D
  if (picks A Z).Nonempty then
    evaluate d e ctx.common ctx.extra ctx.dark ctx.recent ctx.active ctx.blocks
      (Assignment.coeff (L.map fun i => padded (earlyK ctx.load d e) (fees i)))
      (duplex (M.map (endPairs ctx d Z M)))
  else 0

theorem canonicalBound (w : ℕ) (cs : List Assignment.Block)
    (A Z : Chart) (fees : D ⊕ A.D → Bool → ℚ) (L : List (D ⊕ A.D)) (M : List Z.D)
    (nd : L.Nodup) (full : L.toFinset=univ) (nd' : M.Nodup) (full' : M.toFinset=univ)
    {v : ℚ} (cap : canonical (context g r b w cs) A Z fees L M ≤ v) :
    Calculated (g:=g) (r:=r) (b:=b) cs w A Z fees v := by
  unfold Calculated
  unfold canonical at cap
  dsimp only at cap ⊢
  split
  · rename_i ok
    rw [if_pos ok] at cap
    let d := Fintype.card (D ⊕ A.D)
    let e := Fintype.card Z.D
    let ctx := context g r b w cs
    let Y := endPairs ctx d Z M
    let X := L.map fun i => padded (earlyK ctx.load d e) (fees i)
    refine ⟨fun B t => cell d e B.card ctx.extra t cs X (M.map (resolve Y B))
      (unpaidList (D:=D) A Z B g r b t) ctx.active,?_,?_⟩
    · intro B t _ _
      have eq : lastClass (H:=H) (D:=D) A Z B w M = resolve Y B := by
        funext i
        unfold lastClass resolve
        split <;> rfl
      refine ⟨L,M,nd,full,nd',full',?_⟩
      rw [eq]
      exact le_rfl
    exact (collapse d ctx.common ctx.extra ctx.dark ctx.recent ctx.active cs X Y M nd' full').le.trans cap
  rename_i off
  rwa [if_neg off] at cap

#print axioms canonicalBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
