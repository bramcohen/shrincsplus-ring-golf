import Uniform2754ChainRepairFourBase
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins

namespace Forty
open PhysicalRanks Paired
variable {A T L : Finset (Fin n)} {r : Fin n → Run} {F : Assign n} {i : Fin n}

def source (w : Contacts.Path) (T A : Finset (Fin n)) (r : Fin n → Run) (i : Fin n) :=
  (pool 40 T i).filter fun x => i∈A → Models (play x) w 40 (r i)

def front (A : Finset (Fin n)) (r : Fin n → Run) (i : Fin n) :=
  if i∈A then directMass (r i) (2^46) else (2^46:ℚ)

def box (w : Contacts.Path) (T A : Finset (Fin n)) (r : Fin n → Run)
    (L : Finset (Fin n)) (F : Assign n) (i : Fin n) :=
  let D := source w T A r i
  if i∈L then
    (D.filter fun x => Reentry.Partial.allowed (w.site 44) ((r i).atSlot 3).live ((play x).site 44))
      ×ˢ (univ : Finset PhysicalRanks.Column)
  else if i∈T ∧ i∉A then
    let e := (F i).getD (0,0)
    (D ×ˢ (univ : Finset PhysicalRanks.Column)).filter fun p => extendedSite (play p.1) p.2 e.1=e.2
  else D ×ˢ (univ : Finset PhysicalRanks.Column)

def localPrice (A : Finset (Fin n)) (r : Fin n → Run) (L : Finset (Fin n)) (i : Fin n) :=
  front A r i * (if i∈L then volume ((r i).atSlot 3).live else 1)*1020

def success (w : Contacts.Path) (L : Finset (Fin n)) (a : Fin n → Seed × PhysicalRanks.Column) (b : PhysicalRanks.Column) :=
  Guard (fun j : ↥L => realize ((play (a j.val).1).site 44) (a j.val).2) (realize (w.site 44) b)

def winners (w : Contacts.Path) (T A : Finset (Fin n)) (r : Fin n → Run)
    (L : Finset (Fin n)) (F : Assign n) (b : PhysicalRanks.Column) :=
  (Fintype.piFinset (box w T A r L F)).filter fun a => success w L a b

theorem capSource (p : r∈traces A) (j : i∈A) :
    ((source w T A r i).card:ℚ) ≤ front A r i := by
  rw [front,if_pos j]
  exact sparseCount (directSource (fun _ m => (mem_filter.mp m).2 j)
    ((traced p).2.mpr j) (traced p).1 (by decide : 40+4≤44))

theorem capOff (p : r∈traces A) (j : i∉L) :
    ((box w T A r L F i).card:ℚ) ≤ localPrice A r L i := by
  simp only [localPrice,box,if_neg j,mul_one]
  split
  · rename_i g
    rw [front,if_neg g.2]
    let e := (F i).getD (0,0)
    rw [←sum_boole,sum_product,sum_comm]
    simp only [sum_boole]
    exact (sum_le_sum (fun c _ => uniformStamp w (source w T A r i) e c)).trans
      (by rw [sum_const,card_univ,cardColumn,nsmul_eq_mul,Nat.cast_ofNat,mul_comm])
  rename_i no
  rw [card_product,card_univ,cardColumn,Nat.cast_mul,Nat.cast_ofNat]
  apply mul_le_mul_of_nonneg_right _ (by norm_num)
  by_cases z : i∈A
  · exact capSource p z
  rw [front,if_neg z]
  exact offPool (fun h => no ⟨h,z⟩) (filter_subset _ _)

theorem fiber (w : Contacts.Path) (D : Finset Seed) (e : Bool) (y : Site × PhysicalRanks.Column) :
    ((((D.filter fun x => Reentry.Partial.allowed (w.site 44) e ((play x).site 44))
      ×ˢ (univ : Finset PhysicalRanks.Column)).filter (fun x => extractSite play x=y)).card) ≤
      if Reentry.Partial.allowed (w.site 44) e y.1 then (D.filter (fun x => (play x).site 44=y.1)).card else 0 := by
  split
  · apply card_le_card_of_injOn Prod.fst
    · rintro ⟨x,c⟩ h
      obtain ⟨v,z⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_product.mp v).1).1,congrArg Prod.fst z⟩
    intro x hx z hz q
    exact Prod.ext q (congrArg (fun t : Site × PhysicalRanks.Column => t.2) ((mem_filter.mp hx).2.trans (mem_filter.mp hz).2.symm))
  rename_i h
  rw [nonpos_iff_eq_zero,card_eq_zero]
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨v,z⟩ := mem_filter.mp hx
  apply h
  rw [←z]
  exact (mem_filter.mp (mem_product.mp v).1).2

theorem capOn (p : r∈traces A) (j : i∈L) (y : Site × PhysicalRanks.Column) :
    (((box w T A r L F i).filter (fun x => extractSite play x=y)).card:ℚ) ≤
      localPrice A r L i * (side (w.site 44) ((r i).atSlot 3).live y.1/Fintype.card PhysicalRanks.Column) := by
  simp only [localPrice,box,if_pos j,cardColumn,Nat.cast_ofNat]
  rw [←mul_div_assoc,mul_right_comm _ _ (1020:ℚ),mul_assoc _ (volume _),sideWeight]
  refine (Nat.cast_le.mpr (fiber ..)).trans ?_
  split
  · rw [mul_one,mul_div_cancel_right₀ _ (by norm_num : (1020:ℚ)≠0)]
    by_cases l : i∈A
    · exact (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans (capSource p l)
    rw [front,if_neg l]
    exact sparseCount (freeSource (d:=44) le_rfl fun _ m _ u =>
      (mem_filter.mp m).2.trans (mem_filter.mp u).2.symm)
  simp
#print axioms capOn
end Forty
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

