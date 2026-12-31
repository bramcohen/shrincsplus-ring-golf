import Alias29Alphabet
import Alias29HeaderMixture
import Alias29HeaderUniform
import Alias29ContactsMix
namespace Alias29.Header.Price
open Finset Short2755.Primary.RootGame.Alias29
open Short2755.Primary.RootGame.Alias29.PhysicalRanks
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000

def endpoint (x : ℕ) (r : Fin (2^27)) : Site :=
  ⟨(2^27*x + r.val)%2049,Nat.mod_lt _ (by decide)⟩

def suffix (x : ℕ) (y : Site) : ℚ :=
  ((univ.filter (fun r => endpoint x r = y)).card:ℚ)/2^27

theorem suffix_max (x : ℕ) (y : Site) : suffix x y ≤ 1/2048 := by
  have h : (univ.filter (fun r => endpoint x r = y)).card ≤ 65536 := by
    refine le_trans (b:=(range 65536).card) ?_ (card_range _).le
    apply card_le_card_of_injOn (fun i => i.val/2048)
    · intro i _
      exact mem_range.mpr (by dsimp;omega)
    · intro i hi j hj e
      have eq := congrArg Fin.val ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
      change (2^27*x+i.val)%2049 = (2^27*x+j.val)%2049 at eq
      change i.val/2048 = j.val/2048 at e
      apply Fin.ext; omega
  exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num : (0:ℚ) ≤ 2^27)).trans
    (by norm_num)

theorem suffix_sum (x : ℕ) : ∑ y, suffix x y = 1 := by
  have e (y : Site) : suffix x y =
      ∑ r : Fin (2^27), if endpoint x r = y then (1:ℚ)/2^27 else 0 := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,←mul_div_assoc,mul_one]
    rfl
  simp_rw [e]
  rw [sum_comm]
  norm_num

theorem suffix_ok (z : Site) (x : ℕ) : Bounds z (suffix x) (1/2048) (1/2048) where
  pos y := by unfold suffix; positivity
  total := suffix_sum x
  center := suffix_max x z
  other y _ := suffix_max x y
  valid := by norm_num

def chargeSuffix {q : ℕ} (z : Site) (x : Fin q → ℕ) : ℚ :=
  moment z (fun i => suffix (x i)) 1

theorem charged {q : ℕ} (z : Site) (x : Fin q → ℕ)
    (h0 : mixPrice 0 = 0) (h1 : mixPrice 1 = 2320/7282800)
    (h2 : mixPrice 2 = 398525632/51999192000)
    (h3 : mixPrice 3 = 13860051953680/371274230880000) :
    chargeSuffix z x ≤ guardTop q/(guardBot:ℚ) := by
  have h := (physicalPacked z (fun i => suffix (x i))
    (fun _ => 1/2048) (fun _ => 1/2048) (fun i => suffix_ok z _)).1
  rw [mixBinomial,Fintype.card_fin,show (7:ℚ)*(1/2048) = active by decide +kernel] at h
  exact h.trans (mixBound q mixPrice mixRange h0 h1 h2 h3)

def firstCount := ((List.range 255).filter (fun i =>
  _root_.Alias29.Alphabet.digit (_root_.Alias29.Alphabet.word _root_.Alias29.Alphabet.top i) 0 == 0)).length
theorem first : firstCount = 87 := by decide +kernel

abbrev Traces (k : Fin 3) (q : ℕ) := Fin q → Fin (volume (16*2^k.val))
def projected {k : Fin 3} {q : ℕ} (o : Fin (16*2^k.val)) (S : Finset (Traces k q)) (x : Site) :=
  (∑ v ∈ S, Price.iid (Price.uniform o).p v *
    ((chargeSuffix x (fun i => (v i).val):ℚ):ℝ)) * (firstCount/255:ℝ)

theorem conditional {q : ℕ} (k : Fin 3) (hq : q ≤ 98)
    (o : Fin (16*2^k.val)) (S : Finset (Traces k q)) (z : ℕ) (x : Site)
    (hs : ∀ v ∈ S, ∃ s : Stream q,
      Rooted s (16*2^k.val) ∧ s.z=z ∧ aligned s (Price.uniform o) s v)
    (h0 : mixPrice 0 = 0) (h1 : mixPrice 1 = 2320/7282800)
    (h2 : mixPrice 2 = 398525632/51999192000)
    (h3 : mixPrice 3 = 13860051953680/371274230880000) :
    projected o S x ≤ (raw k q:ℝ) := by
  have hh := sampled k z o S hs hq
  have u : ∀ v : Traces k q, (chargeSuffix x (fun i => (v i).val):ℝ) ≤
      (guardTop q:ℝ)/guardBot := by
    intro v
    have h := (Rat.cast_le (K:=ℝ)).mpr (charged x (fun i => (v i).val) h0 h1 h2 h3)
    push_cast at h; exact h
  unfold projected raw
  rw [first]
  push_cast
  apply mul_le_mul_of_nonneg_right _ (by norm_num)
  apply le_trans _ (mul_le_mul_of_nonneg_right hh (by positivity))
  rw [sum_mul]
  apply sum_le_sum
  intro v _
  exact mul_le_mul_of_nonneg_left (u v)
    (prod_nonneg (fun i _ => div_nonneg zero_le_one (Nat.cast_nonneg _)))
#print axioms conditional
end
end Alias29.Header.Price
-- probe orig032 1231
