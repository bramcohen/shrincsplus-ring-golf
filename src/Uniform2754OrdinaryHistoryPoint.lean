import Uniform2754OrdinaryHistoryTriple
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

abbrev Column := ℕ × ℕ × ℕ

def below (v w : Column) := v.1 ≤ w.1 ∧ v.2.1 ≤ w.2.1 ∧ v.2.2 ≤ w.2.2

def under (v : Column) (L : List Column) := ∃ w ∈ L,below v w

def hit (x n y : ℕ) := ((univ.filter fun u : Fin (2^n) =>
    (x*2^n+u.val)%2049 = y).card : ℚ) / 2^n

def price (x n y : ℕ) :=
  if (y+2049-(x*2^n)%2049)%2049 < 2^n then 2^(11-n) else 0

theorem pointFee (x n y : ℕ) : hit x n y ≤ (price x n y:ℚ)/2048 := by
  unfold price hit
  split
  · have sizeBound : 2^n ≤ 2048 * 2^(n-11) := by
      rw [show 2048 = (2:ℕ)^11 by decide,←pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have count : (univ.filter fun u : Fin (2^n) =>
        (x*2^n+u.val)%2049 = y).card ≤ 2^(n-11) := by
      refine le_trans (b:=(range (2^(n-11))).card) ?_ (card_range _).le
      apply card_le_card_of_injOn (fun u => u.val/2048)
      · intro i _
        exact mem_range.mpr (by dsimp;omega)
      · intro i hi l hl eq
        have z := (mem_filter.mp hi).2.trans (mem_filter.mp hl).2.symm
        change i.val/2048=l.val/2048 at eq
        apply Fin.ext
        omega
    refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr count) (by positivity)).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    norm_cast
    rw [show 2048 = (2:ℕ)^11 by decide,←pow_add,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rename_i h
  have e : (univ.filter fun u : Fin (2^n) => (x*2^n+u.val)%2049 = y) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro u _ a
    have eq : (y+2049-(x*2^n)%2049)%2049 = u.val%2049 := by omega
    exact h (by rw [eq];exact lt_of_le_of_lt (Nat.mod_le _ _) u.isLt)
  simp [e]

def profile (a c d bit y : ℕ) : Column :=
  (price 1024 (d-a) y,price 1025 (d-1) y,price ((1024+2^c)*2+bit) (d-c-1) y)

def valid (a c : ℕ) := a ≤ 1 ∧ c ≤ 1 ∧ 1 ≤ a+c

def terminal (c : ℕ) : Column := (1,1,1+c)

theorem late {a c d : ℕ} (h : valid a c) (hd : 12 ≤ d) (bit y : ℕ) :
    below (profile a c d bit y) (terminal c) := by
  unfold valid at h
  unfold below profile terminal price
  have e : 11-(d-a) = 0 := by omega
  have r : 11-(d-1) = 0 := by omega
  have v : 2^(11-(d-c-1)) ≤ 1+c := by
    rcases show 11-(d-c-1)=0 ∨ 11-(d-c-1)=1 ∧ c=1 by omega with w|⟨w,z⟩ <;> simp_all
  simp only [e,r,pow_zero]
  split_ifs <;> omega

theorem mature {a c d : ℕ} (h : valid a c) (hd : 13 ≤ d) (bit y : ℕ) :
    below (profile a c d bit y) (1,1,1) := by
  unfold valid at h
  unfold below profile price
  simp only [show 11-(d-a)=0 by omega,show 11-(d-1)=0 by omega,show 11-(d-c-1)=0 by omega,pow_zero]
  split_ifs <;> omega
#print axioms pointFee
#print axioms late
#print axioms mature
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
