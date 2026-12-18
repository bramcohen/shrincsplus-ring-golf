import RootCountTable
namespace Short2755.Primary.RootGame.CountCert
open Windows Second
open _root_.Short2755.Primary.Grid.Join.Measure
noncomputable section
set_option maxHeartbeats 240000
set_option maxRecDepth 2600
set_option exponentiation.threshold 100000

theorem interval {m s j Z Zm : ℕ} (hZ : 0 < Z) (hY : 0 < Zm) (hs : 0 < s)
    (he : m*s ≤ (m*s/Z+1)*Zm) {V : ℝ} (hl : Zm ≤ V) (hu : V ≤ Z) :
    ((s:ℝ)/V)^j * Real.exp (-((m:ℝ)*(s/V))) ≤
      max (((s:ℝ)/Z)^j * Real.exp (-((m:ℝ)*(s/Z))))
          (((s:ℝ)/Zm)^j * Real.exp (-((m:ℝ)*(s/Zm)))) := by
  have hY' : (0:ℝ) < Zm := by exact_mod_cast hY
  have hZ' : (0:ℝ) < Z := by exact_mod_cast hZ
  have hv := hY'.trans_le hl
  apply peak j (by positivity) (by positivity)
    (div_le_div_of_nonneg_left (by positivity) hv hu)
    (div_le_div_of_nonneg_left (by positivity) hY' hl)
  rcases Nat.lt_or_ge (m*s/Z) j with h | h
  · right
    rw [←mul_div_assoc, div_le_iff₀ hY']
    exact_mod_cast he.trans (Nat.mul_le_mul_right _ h)
  · left
    rw [←mul_div_assoc, le_div_iff₀ hZ']
    exact_mod_cast (Nat.mul_le_mul_right _ h).trans (Nat.div_mul_le_self _ _)

theorem atEnds (Z Zm n s a b j : ℕ) (hj : j ≤ 128) (hn : 128 ≤ n)
    (hz : 0 < Z) (hy : 0 < Zm) (sf : 0 < s ∧ s ≤ Zm)
    (h : (n-128)*s ≤ ((n-128)*s/Z+1)*Zm)
    (h0 : (n:ℝ)^j / j.factorial * (((s:ℝ)/Z)^j *
      Real.exp (-(((n-128:ℕ):ℝ)*((s:ℝ)/Z)))) ≤ (a:ℝ)/2^120)
    (h1 : (n:ℝ)^j / j.factorial * (((s:ℝ)/Zm)^j *
      Real.exp (-(((n-128:ℕ):ℝ)*((s:ℝ)/Zm)))) ≤ (b:ℝ)/2^120)
    {V : ℝ} (hl : Zm ≤ V) (hu : V ≤ Z) :
    (n.choose j : ℝ) * ((s:ℝ)/V)^j * (1 - (s:ℝ)/V)^(n-j)
       ≤ ((max a b : ℕ) : ℝ)/2^120 := by
  have hv : (0:ℝ) < V := lt_of_lt_of_le (by exact_mod_cast hy) hl
  have hr : (s:ℝ)/V ≤ 1 :=
    (div_le_one hv).mpr ((show (s:ℝ) ≤ Zm by exact_mod_cast sf.2).trans hl)
  have x := interval (j:=j) hz hy sf.1 h hl hu
  refine (binom_le (by positivity) hr hj hn).trans
    ((mul_le_mul_of_nonneg_left x (by positivity)).trans ?_)
  rw [mul_max_of_nonneg _ _ (by positivity),Nat.cast_max,←max_div_div_right (by positivity)]
  exact max_le_max h0 h1

theorem realMass [d : Data] (h : @Cert d) (k : Fin 3) (j : ℕ) (hj : j ≤ 128)
    {V : ℝ} (hl : Zm ≤ V) (hu : V ≤ Z) :
    (Second.LD.choose j : ℝ) * ((slot k:ℝ)/V)^j * (1 - (slot k:ℝ)/V)^(Second.LD-j)
       ≤ (wy 1 k j : ℝ)/2^120 := by
  have sf : 0 < slot k ∧ slot k ≤ Zm := by fin_cases k <;> decide +kernel
  have hn : 128 ≤ Second.LD := le_trans (by decide : 128 ≤ 2^40) (Nat.le_add_right _ _)
  have p0 := pe_le (j:=j) h k.isLt (by decide : 0 < 2) (by decide +kernel)
  have p1 := pe_le (j:=j) h k.isLt (by decide : 1 < 2) (by decide +kernel)
  rw [show Y 0 = Z from rfl] at p0
  rw [show Y 1 = Zm from rfl] at p1
  rw [wy,if_neg (by decide : 1 ≠ 2)]
  exact atEnds Z Zm Second.LD (slot k) (pe 0 k j) (pe 1 k j) j hj hn
    (by decide +kernel) (by decide +kernel) sf (h k k.isLt).1
    p0 p1 hl hu

def prob (n : ℕ) (p : ℚ) (j : ℕ) : ℚ := n.choose j * p^j * (1-p)^(n-j)
def mass (r : Row) (k j : ℕ) := (@wy (Cap.rowData r) 1 k j : ℚ) / 2^120

theorem toRat (n s a j : ℕ) (V : ℚ)
    (h : (n.choose j : ℝ) * ((s:ℝ)/(V:ℝ))^j * (1 - (s:ℝ)/(V:ℝ))^(n-j) ≤ (a:ℝ)/2^120) :
    prob n ((s:ℚ)/V) j ≤ (a:ℚ)/2^120 := by
  unfold prob
  apply (Rat.cast_le (K:=ℝ)).mp
  push_cast
  exact h

theorem massBound (r : Row) (hr : r ∈ tightTable) (k : Fin 3) (j : ℕ) (hj : j ≤ 128)
    {V : ℚ} (hl : Zm ≤ V) (hu : V ≤ Z) :
    prob (2^40+r.cap) (Distinct.rate V k) j ≤ mass r k j := by
  have ht : 2^40+r.cap = @Second.LD (Cap.rowData r) := by
    unfold Second.LD NW
    rw [(Cap.table r hr).1]
  rw [ht]
  have b := @realMass (Cap.rowData r) (table r hr) k j hj (V:=(V:ℝ)) (by exact_mod_cast hl) (by exact_mod_cast hu)
  exact toRat (@Second.LD (Cap.rowData r)) (slot k) (@wy (Cap.rowData r) 1 k j) j V b
#print axioms massBound
end
end Short2755.Primary.RootGame.CountCert
