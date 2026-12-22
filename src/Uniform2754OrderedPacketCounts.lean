import Uniform2754OrderedSlotTable
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000

namespace Coins.Account.SlotPrice
open PhysicalRanks Paired Wide.Repair.Hybrid Paths
variable {n : ℕ}


open Colors CarrierFinite

open Rolling CarrierAccept
variable {s r : ℕ} {a : Fin 4}
variable {g q f d : ℕ} {M : Policies} {z : Lanes n} {p : Census}
    {σ : CarrierAccept.Shape} {t : Colors.Strip}

variable {R A D : Finset (Fin n)} {k b l h j fuel : ℕ} {P : Policy}

instance groupDec : DecidableEq SlotPrice.Group := Classical.typeDecidableEq _

def splits (v : Visit) (m : ℕ) : Finset Group :=
  (range (m+1)).image fun i => ⟨v,i,m-i⟩

theorem splitMem (R : Finset (Fin n)) (v : Visit) (U : Finset (Fin n)) :
    summarizeStamp R (v,U) ∈ splits v U.card := by
  have sub : (U∩R).card ≤ U.card := card_le_card inter_subset_left
  have eq := card_sdiff_add_card_inter U R
  refine mem_image.mpr ⟨(U∩R).card,mem_range.mpr (by omega),?_⟩
  unfold summarizeStamp
  simp only [Group.mk.injEq,true_and]
  omega

abbrev Tail := List ℕ × List Group × ℕ

def tails (s : ℕ) (a : Fin 4) (b : ℕ) : ℕ → ℕ → ℕ → Finset Tail
  | 0,_,u => {([],[],u)}
  | l+1,h,u =>
    if h=0 then {([],[],u)}
    else (Ico b (Wide.Repair.cut s a)).biUnion fun k =>
      (splits (stampVisit s a k) 1).biUnion fun v =>
        (tails s a b l (h-capacity s a k) (u+1)).image
          fun y => (k::y.1,v::y.2.1,y.2.2)

theorem tailMem (R : Finset (Fin n)) {xs : Hybrid.Packet (Fin n)}
    (ok : bag s a b l h A xs) :
    (xs.map Prod.snd,(packetStamps s a xs).map (summarizeStamp R),(grow A xs).card) ∈
      tails s a b l h A.card := by
  induction xs generalizing l h A with
  | nil =>
    cases l with
    | zero => simp [tails,packetStamps,grow]
    | succ l =>
      have hh : h=0 := ok.resolve_right (Nat.succ_ne_zero _)
      simp [tails,hh,packetStamps,grow]
  | cons x xs ih =>
    obtain ⟨i,k⟩ := x
    cases l with
    | zero => exact False.elim ok
    | succ l =>
      obtain ⟨pos,out,lo,hi,more⟩ := ok
      have t := ih more
      rw [card_insert_of_notMem out] at t
      have mv := splitMem R (stampVisit s a k) {i}
      rw [card_singleton] at mv
      rw [tails,if_neg pos.ne']
      exact mem_biUnion.mpr ⟨k,mem_Ico.mpr ⟨lo,hi⟩,
        mem_biUnion.mpr ⟨_,mv,mem_image_of_mem _ t⟩⟩

#print axioms tailMem
end Coins.Account.SlotPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
