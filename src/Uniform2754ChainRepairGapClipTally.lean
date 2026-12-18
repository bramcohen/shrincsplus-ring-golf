import Uniform2754ChainRepairGapClipSingle
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

namespace Single
variable {u b c : ℕ} {f : Bits 4}

theorem singleVal (g : Status) (p : Option Bool) (r : Role) :
    single u b f r g p c (fun _ => 1) =
      (cash c g p (offers g u b f r):ℚ)/16 := by
  unfold single cash
  have e (L : List Choice) :
      (L.map (mass16 c g p)).sum = ∑ i : Fin L.length,mass16 c g p (L.get i) := by
    have a : (List.ofFn L.get).map (mass16 c g p) = L.map (mass16 c g p) := by rw [List.ofFn_get]
    rw [←a,List.map_ofFn,List.sum_ofFn];rfl
  rw [e,Nat.cast_sum,sum_div]
  exact sum_congr rfl fun _ _ => by simp [measured]

theorem singlePos (g : Status) (p : Option Bool) (r : Role) :
    0 ≤ single u b f r g p c (fun _ => 1) := by rw [singleVal];positivity

theorem warm (hc : c<4) :
    single u b f none .centered none c (fun _ => 1) ≤ 1 := by
  have h := inactive ⟨c,hc⟩
  rw [singleVal,div_le_iff₀ (by norm_num),one_mul]
  exact_mod_cast h

theorem cool (hc : c<4) (d : Option Bool) :
    single u b f none .pending d c (fun _ => 1) ≤ if d=none then 1 else 8 := by
  have t : starts u b < 5 := by unfold starts;split_ifs <;> decide
  have h := unlabelled ⟨c,hc⟩ ⟨starts u b,t⟩ d
  rw [singleVal,div_le_iff₀ (by norm_num)]
  by_cases e : d=none
  · rw [if_pos e] at h ⊢
    rw [one_mul]
    exact_mod_cast h
  rw [if_neg e] at h ⊢
  norm_num
  exact_mod_cast h

theorem assignedCost (hc : c<4) (i : Fin 4) (o : Bool) :
    single u b f (some (i,o)) .pending (some (side i)) c (fun _ => 1) ≤
      if o then 8 else 3 := by
  rw [singleVal,div_le_iff₀ (by norm_num)]
  have h := labelled ⟨c,hc⟩ i (f i) o
  simp only [offers,Status.live,Bool.false_eq_true,false_or]
  split
  · cases o <;> norm_num [cash]
  cases o <;> norm_num at h ⊢ <;> exact_mod_cast h
#print axioms assignedCost
end Single
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
