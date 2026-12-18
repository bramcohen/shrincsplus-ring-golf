import Alias29Paths
import Alias29Decode
namespace Short2755.Primary.RootGame.Alias29.Paths
open Finset _root_.Alias29.Alphabet
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
abbrev Vector11 := (i : Fin 11) → Fin (radix i.val)
def vector : Symbols ≃ Vector11 × Fin 255 where
  toFun s := ((fun i => match i with
    | ⟨0,_⟩ => s.1
    | ⟨1,_⟩ => s.2.1
    | ⟨2,_⟩ => s.2.2.1
    | ⟨3,_⟩ => s.2.2.2.1
    | ⟨4,_⟩ => s.2.2.2.2.1
    | ⟨5,_⟩ => s.2.2.2.2.2.1
    | ⟨6,_⟩ => s.2.2.2.2.2.2.1
    | ⟨7,_⟩ => s.2.2.2.2.2.2.2.1
    | ⟨8,_⟩ => s.2.2.2.2.2.2.2.2.1
    | ⟨9,_⟩ => s.2.2.2.2.2.2.2.2.2.1
    | ⟨10,_⟩ => s.2.2.2.2.2.2.2.2.2.2.1
    ), s.2.2.2.2.2.2.2.2.2.2.2)
  invFun x := (x.1 0,x.1 1,x.1 2,x.1 3,x.1 4,x.1 5,x.1 6,x.1 7,x.1 8,x.1 9,x.1 10,x.2)
  left_inv _ := rfl
  right_inv x := by
    apply Prod.ext
    · funext i
      fin_cases i <;> rfl
    · rfl

def splitRanks := decode.trans vector
variable {H : Type} [Fintype H] (p : Tapes H) (u : H → ℕ → ℕ)
def good (r : Word44) := Fintype.piFinset (fun i : Fin 11 => targets p u r i.val)
theorem volume (r : Word44) (fallback : Word44 → ℕ → Bool) :
    ((good p u r).card : ℚ) / Fintype.card Vector11 = Lanes.mass (frames p u fallback r) := by
  rw [fraction,good,Fintype.card_piFinset,Fintype.card_pi,Nat.cast_prod,Nat.cast_prod,
    ← prod_div_distrib,← Fin.prod_univ_eq_prod_range]
  simp only [Fintype.card_fin]
theorem splitMean (r : Word44) (fallback : Word44 → ℕ → Bool) (f : Fin 255 → ℚ) :
    (∑ z : Fin (255^15), if (splitRanks z).1 ∈ good p u r then f (splitRanks z).2 else 0) /
      (255:ℚ)^15 = Lanes.mass (frames p u fallback r) * ((∑ j, f j)/255) := by
  have h := Fintype.card_congr splitRanks
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at h
  have c : (255:ℚ)^15 = (Fintype.card Vector11:ℚ)*255 := by exact_mod_cast h
  rw [← volume,c,Equiv.sum_comp splitRanks (fun y => if y.1 ∈ good p u r then f y.2 else 0),
    Fintype.sum_prod_type]
  simp only [← ite_sum_zero, ← sum_filter,filter_univ_mem,sum_const,nsmul_eq_mul]
  ring
#print axioms splitMean
end
end Short2755.Primary.RootGame.Alias29.Paths
