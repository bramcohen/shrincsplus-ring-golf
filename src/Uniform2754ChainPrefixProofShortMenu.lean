import Uniform2754ChainPrefixProofShortSeat
import Alias29ContactsPairRankMenu
import Uniform2754ChainRepairGapClipGrow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


namespace Mixed.Ending
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
variable {u c : ℕ} {b : Fin 11} {g : Fin n → Status}
    {f : Bits 4} {w : Window}




variable {Y : Pay}


open _root_.Alias29.CDF
variable (b : Fin 11) (c u k : ℕ) (p : Bool → ℕ) (m : Mask) (t : Quad) (R : ℕ)

theorem groupValue (i : Fin 4) (a : Bool) (hb : 2≤b.val) :
    ((slotList (starts u b.val) i).map (shortField b c .pending (some a) t R)).sum =
    if a=side i then sDigit b c t R i else 0 := by
  have s : ¬ i.val<starts u b.val := by unfold starts; split_ifs <;> omega
  by_cases y : a=side i
  · simp [slotList,sDigit,s,y]
  simp only [slotList,if_neg s,if_neg y]
  apply List.sum_eq_zero
  intro r hr
  obtain ⟨w,h,rfl⟩ := List.mem_map.mp hr
  simp [shortField,mass16,tagsSlot i w h,y]

def charges (a : Bool) :=
  if a then sDigit b c t R 2 + sDigit b c t R 3
  else sDigit b c t R 0 + sDigit b c t R 1

theorem shortMenu (a : Bool) (hb : 2≤b.val) :
    shortBooth b c u (fun _ => false) none .pending (some a) t R = charges b c t R a := by
  simp only [shortBooth,offers,menuSlots,List.map_cons,List.sum_cons,List.map_append,List.sum_append,
    groupValue b c u t R _ _ hb]
  have dark : shortField b c .pending (some a) t R (.plain .dark)=0 := by
    simp [shortField,mass16,band,Choice.shape]
  rw [dark]
  have y : side 0 = false ∧ side 1 = false ∧ side 2 = true ∧ side 3 = true := by decide
  cases a <;> simp only [charges,y.1,y.2.1,y.2.2.1,y.2.2.2,if_true,Bool.true_eq_false,
    Bool.false_eq_true,if_false,zero_add,add_zero]

#print axioms shortMenu
end Mixed.Ending
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
