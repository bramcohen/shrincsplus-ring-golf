import Alias29PathRanks
namespace Short2755.Primary.RootGame.Alias29.Paths
open Finset Contacts _root_.Alias29.Alphabet
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
def cap (b : ℕ) := if b = 0 then 7 else if b = 1 then 6 else if b < 8 then 8 else 7
def sumAt (b : ℕ) := if b = 0 then 8 else if b = 1 then 9 else 12
theorem allowed (b : ℕ) (z : Fin (radix b)) :
    _root_.Alias29.Alphabet.valid (cap b) (sumAt b) (word (lookup b) z.val) := by
  have h := z.isLt
  unfold radix at h
  unfold lookup cap sumAt
  split_ifs at * <;> first | omega | exact topOK _ h | exact secondOK _ h | exact middleOK _ h | exact lastOK _ h
theorem bounded (b : ℕ) (z : Fin (radix b)) (t : ℕ) : digitAt b z t ≤ cap b := by
  obtain ⟨a,c,d,e,_⟩ := allowed b z
  unfold digitAt
  have h : t%4 = 0 ∨ t%4 = 1 ∨ t%4 = 2 ∨ t%4 = 3 := by omega
  rcases h with h|h|h|h <;> rw [h] <;> assumption
def ordinary (v : Vector11) (t : ℕ) :=
  if h : t/4 < 11 then digitAt _ (v ⟨t/4,h⟩) t else 0
theorem ordinaryAt (v : Vector11) (t : ℕ) (i : Fin 11) (h : t/4 = i.val) :
    ordinary v t = digitAt _ (v i) t := by
  unfold ordinary
  simp only [dif_pos (show t/4 < 11 by omega)]
  rcases i with ⟨j,hj⟩
  change t/4 = j at h
  subst_vars
  rfl
variable {H : Type} [Fintype H] (p : Tapes H) (u : H → ℕ → ℕ)
theorem passes (r : Word44) (v : Vector11) :
    v ∈ good p u r ↔ ∀ t < 44, Direct p (fromRoute r) u (ordinary v) t := by
  simp only [good,Fintype.mem_piFinset,targets,mem_filter,mem_univ,true_and]
  constructor
  · intro h t ht
    let b : Fin 11 := ⟨t/4,by omega⟩
    have a := h b ⟨t%4,by omega⟩
    rw [show 4*b.val + (⟨t%4,by omega⟩ : Fin 4).val = t by dsimp [b]; omega] at a
    simpa only [Direct,GoodSend,ordinaryAt v t b rfl] using a
  · intro h b i
    have a := h (4*b.val+i.val) (by omega)
    rw [Direct,GoodSend,ordinaryAt v _ b (by omega)] at a
    exact a

theorem physicalMean (r : Word44) (fallback : Word44 → ℕ → Bool) (f : Fin 255 → ℚ) :
    (∑ z : Fin (255^15), if ∀ t < 44, Direct p (fromRoute r) u (ordinary (splitRanks z).1) t
       then f (splitRanks z).2 else 0) / (255:ℚ)^15 =
      Lanes.mass (frames p u fallback r) * ((∑ j, f j)/255) := by
  rw [← splitMean p u r fallback f]
  apply congrArg (fun y : ℚ => y / (255:ℚ)^15)
  apply sum_congr rfl
  intro z _
  by_cases h : (splitRanks z).1 ∈ good p u r
  · rw [if_pos ((passes p u r _).mp h), if_pos h]
  · rw [if_neg (mt (passes p u r _).mpr h), if_neg h]
#print axioms physicalMean
#print axioms bounded
end
end Short2755.Primary.RootGame.Alias29.Paths
