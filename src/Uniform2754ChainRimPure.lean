import Uniform2754ChainRimLists
import Uniform2754ChainRimMore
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


namespace PackedRow
open Signed

def availableCards (u : Cards) := ∀ C ∈ u,C.Nonempty

theorem ready (A : Chart) (L : Order A.D) :
    availableCards (L.list.map A.menu) ↔ ∀ i,(A.menu i).Nonempty := by
  constructor
  · exact fun h i => h _ (List.mem_map.mpr ⟨i,L.covers _,rfl⟩)
  intro h C hC
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hC
  exact h i

def finalRates (ctx : Context) (d e : ℕ) (V : Cards) :=
  match V with
  | [] => []
  | t::ts => endPair ctx.radius 12 t :: ts.map (endPair ctx.radius (lateK ctx.load d e))

theorem ends (ctx : Context) (d : ℕ) (Z : Chart) (M : List Z.D) (nd : M.Nodup) :
    M.map (endPairs ctx d Z M) = finalRates ctx d (Fintype.card Z.D) (M.map Z.menu) := by
  cases M with
  | nil => rfl
  | cons a M =>
    simp only [List.map_cons,finalRates]
    congr 1
    · simp [endPairs,firstOr]
    rw [List.map_map]
    apply List.map_congr_left
    intro i hi
    have off : a ≠ i := fun eq => (List.nodup_cons.mp nd).1 (eq.symm ▸ hi)
    simp [endPairs,firstOr,off]

def listPrice (ctx : Context) (u v : Cards) (fees : List (Bool → ℚ)) :=
  let d := fees.length
  let e := v.length
  if availableCards u ∧ availableCards v then
    ChainRim.evaluate d e ctx.common ctx.extra ctx.dark ctx.recent ctx.active ctx.blocks
      (Assignment.coeff (fees.map (padded (earlyK ctx.load d e))))
      (duplex (finalRates ctx d e v))
  else 0

theorem eqPrice (ctx : Context) {D : Type} [Fintype D] [DecidableEq D]
    (A Z : Chart) (fees : D ⊕ A.D → Bool → ℚ)
    (L : Order (D ⊕ A.D)) (K : Order A.D) (M : Order Z.D) :
    canonical ctx A Z fees L.list M.list =
      listPrice ctx (K.list.map A.menu) (M.list.map Z.menu) (L.list.map fees) := by
  have accepted : (picks A Z).Nonempty ↔ availableCards (K.list.map A.menu) ∧
      availableCards (M.list.map Z.menu) := by
    rw [ready,ready,←Fintype.piFinset_nonempty,←Fintype.piFinset_nonempty]
    refine ⟨pairNE,?_⟩
    rintro ⟨⟨a,ha⟩,z,hz⟩
    exact ⟨(a,z),mem_product.mpr ⟨ha,hz⟩⟩
  simp only [canonical,listPrice,ends _ _ _ M.list M.unique,accepted,List.length_map,L.length,
    M.length,List.map_map,Function.comp_def]

def input (d : Fin 4) (shift : Bool) (stamps : List ℕ) (u : Cards) : List (Bool → ℚ) :=
  let scores := stamps.map (firstMenu d shift)
  let early := u.map (fun C => menu C earlyUnit)
  if shift then (anchor d :: scores) ++ early else scores ++ early

theorem plainEq (ctx : Context) (d : Fin 4) {a : Scored H} (t : a.D → ℕ)
    (A Z : Chart) (L : Order a.D) (K : Order A.D) (M : Order Z.D) :
    canonical ctx A Z (plainCosts (a:=a) d A t) (L.joint K).list M.list =
      listPrice ctx (K.list.map A.menu) (M.list.map Z.menu)
        (input d false (L.list.map t) (K.list.map A.menu)) := by
  rw [eqPrice _ _ _ _ (L.joint K) K M]
  have key : plainCosts (a:=a) d A t =
      Sum.elim (fun i => firstMenu d false (t i)) (fun j => menu (A.menu j) earlyUnit) := by
    funext i;cases i <;> rfl
  simp only [key,Order.jointMap,input,Bool.false_eq_true,if_false,List.map_map,Function.comp_def]

def pin : Order Unit := ⟨[()],by simp,by ext i; simp⟩

theorem shiftedEq (ctx : Context) (d : Fin 4) {a : Scored H} (t : a.D → ℕ)
    (A Z : Chart) (L : Order a.D) (K : Order A.D) (M : Order Z.D) :
    canonical ctx A Z (shiftCosts (a:=a) d A t) ((pin.joint L).joint K).list M.list =
      listPrice ctx (K.list.map A.menu) (M.list.map Z.menu)
        (input d true (L.list.map t) (K.list.map A.menu)) := by
  rw [eqPrice _ _ _ _ ((pin.joint L).joint K) K M]
  have key : shiftCosts (a:=a) d A t =
      Sum.elim (Sum.elim (fun _ : Unit => anchor d) (fun i => firstMenu d true (t i)))
        (fun j => menu (A.menu j) earlyUnit) := by
    funext i;rcases i with ((u|i)|j) <;> rfl
  simp only [key,Order.jointMap,input,if_true,List.map_map,Function.comp_def,pin,List.map_cons,
    List.map_nil,List.singleton_append]

#print axioms plainEq
#print axioms shiftedEq
end PackedRow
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


namespace PackedRow
open Signed


variable {g : H → Status} {r : H → Choice} {b : H → Run} {d : Fin 4} {u w : ℕ}

structure Prices (h : Clear g r b) (d : Fin 4) where
  payment : ↥(Assignment.common r b) → ℚ
  covers : ∀ n,charge g r b d n ≤ payment n
  cs : List Assignment.Block
  partitioned : Assignment.Partition payment (fun n => aged g r b (pool h n)) univ cs

variable {h : Clear g r b}
def Prices.ctx (p : Prices h d) (w : ℕ) :=
  { context g r b w p.cs with recent := ∑ j,aged g r b j }

theorem firstPositive (d : Fin 4) (s : Bool) (n : ℕ) : 0 ≤ firstMenu d s n true :=
  sum_nonneg fun _ _ => feeNN ..

def finalPrice (ctx : Context) (d : Fin 4) (shift : Bool)
    (tags : List ℕ) (u v : Cards) := listPrice ctx u v.reverse (input d shift tags u)

theorem onePair [Fact _root_.Uniform2754.WarmReplay] (p : Prices h d) (hu : Width u) (dom : Paired.History2754Arrival.domain 7 g)
    (size : Fintype.card H ≤ 28) (fresh0 : ∀ j ∈ Assignment.extra r b,∀ t : Wide.Ticket,
      t.rate u 8 (status g r b j) ≤ (slotUnits w t : ℚ) / 2048)
    {t : Scored H} {tags : List ℕ} {A Z : Chart} {a z : Cards}
    (ts : Stamped t tags) (sa : Shows A a) (sz : Shows Z z)
    (lo : ∀ i,∀ v ∈ A.menu i,d.val ≤ v.d.val) (x : Row H 8) :
    netPlain u d g r b x t A Z ≤ finalPrice (p.ctx w) d false tags a z ∧
    netShift u d g r b x t A Z ≤ finalPrice (p.ctx w) d true tags a z := by
  obtain ⟨tag,ht,L,rfl⟩ := ts
  obtain ⟨K,rfl⟩ := sa
  obtain ⟨M,rfl⟩ := sz
  have starts := activeStart hu dom h d
  have pos : ∀ i, 0 ≤ charge g r b d i := fun _ => by unfold charge;positivity
  have rev : (M.list.map Z.menu).reverse = M.reverse.list.map Z.menu :=
    (List.map_reverse ..).symm
  unfold finalPrice
  rw [rev]
  constructor
  · refine checked h _ _ w starts pos (ChainRim.partition h d) fresh0 size _ _ lo _
      (plainPrice d A Z ht) _ ?_
    let T := L.joint K
    refine canonicalLift h d w A Z _ T.list M.reverse.list T.unique T.all M.reverse.unique
      M.reverse.all ?_ p.payment p.covers p.cs p.partitioned (plainEq (p.ctx w) d (a:=t) tag A Z L K M.reverse).le
    rintro (i|j)
    · exact firstPositive ..
    exact sum_nonneg fun _ _ => feeNN ..
  refine checked h _ _ w starts pos (ChainRim.partition h d) fresh0 size _ _ lo _
    (shiftPrice d A Z ht) _ ?_
  let T := (pin.joint L).joint K
  refine canonicalLift h d w A Z _ T.list M.reverse.list T.unique T.all M.reverse.unique
    M.reverse.all ?_ p.payment p.covers p.cs p.partitioned (shiftedEq (p.ctx w) d (a:=t) tag A Z L K M.reverse).le
  rintro ((i|j)|k)
  · exact feeNN ..
  · exact firstPositive ..
  exact sum_nonneg fun _ _ => feeNN ..

#print axioms onePair
end PackedRow
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
