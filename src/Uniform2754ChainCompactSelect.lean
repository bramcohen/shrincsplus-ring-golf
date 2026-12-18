import Uniform2754ChainCompactEndQuote
namespace Uniform2754.ChainCompact.Selection
open Finset Uniform2754.Small
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000

/-- Two eligible cohorts. This takes any W endpoint through n, including
a cap smaller than n. The common scale is d^N, not d^(n-w). -/
def pick (p d h N n w : ℕ) (v : ℕ → ℕ) :=
  End.sumN w fun a => End.sumN (n-w) fun b =>
    w.choose a * h^a * (n-w).choose b * p^b * d^(N-b) * v (a+b)

theorem multiply (p d N b : ℕ) (hd : 0 < d) (hb : b ≤ N) :
    (d:ℚ)^N * ((p:ℚ)/d)^b = p^b * (d:ℚ)^(N-b) := by
  rw [div_pow,show (d:ℚ)^N = (d:ℚ)^(N-b)*d^b by rw [←pow_add,Nat.sub_add_cancel hb]]
  field_simp

theorem pick_eq (p d h N n w L : ℕ) (v : ℕ → ℕ)
    (hd : 0 < d) (hn : n ≤ N) (hl : 0 < L) :
    (pick p d h N n w v:ℚ) =
    (d:ℚ)^N * L * selected ((p:ℚ)/d) h n w (fun i => (v i:ℚ)/L) := by
  rw [pick,End.castSum,selected,mul_sum]
  apply sum_congr rfl
  intro a _
  rw [End.castSum,mul_sum]
  apply sum_congr rfl
  intro b hb
  rw [mem_range] at hb
  have e := multiply p d N b hd (by omega)
  simp only [coeff,Nat.cast_mul,Nat.cast_pow]
  field_simp
  linear_combination -↑(w.choose a) * (h:ℚ)^a * ↑((n-w).choose b) * ↑(v (a+b)) * e

structure Rates where
  n : ℕ
  h : ℕ
  N : ℕ
  p : ℕ
  d : ℕ
  A : ℕ
  U : ℕ

structure Prices where
  P : ℕ → ℕ → ℕ
  Z : ℕ → ℕ
  W : ℕ

def flood (c : Rates) (v : Prices) (w : ℕ) :=
  pick c.p c.d 4 c.N c.N (c.h+w) v.Z

def charge (c : Rates) (v : Prices) (w : ℕ) :=
  End.sumN c.h fun l => c.h.choose l * pick c.p c.d 2 c.N c.n w (v.P l)

def test (c : Rates) (v : Prices) (w target : ℕ) : Bool :=
  decide (flood c v w + charge c v w + c.d^c.N*w*v.W ≤
          c.d^c.N * (c.A*target + 2*w*v.P 0 1))

def volume (c : Rates) := c.A*c.U
def Q (c : Rates) (v : Prices) :=
  quote c.n c.h c.N ((c.p:ℚ)/c.d) (Mix.single (volume c) v.P v.W)
    (Mix.unitPrice (volume c) v.P) (fun m => (v.Z m:ℚ)/volume c)

structure Valid (c : Rates) : Prop where
  fit : c.h+c.n ≤ c.N
  hd : 0 < c.d
  ha : 0 < c.A
  hu : 0 < c.U

theorem expand (c : Rates) (v : Prices) (w : ℕ) (ok : Valid c) :
    (flood c v w:ℚ) + charge c v w + (c.d:ℚ)^c.N*w*v.W =
    (c.d:ℚ)^c.N*(volume c)*Q c v w + (c.d:ℚ)^c.N*(2*w*v.P 0 1) := by
  have hl : 0 < volume c := Nat.mul_pos ok.ha ok.hu
  have eq : (charge c v w:ℚ) = (c.d:ℚ)^c.N*volume c *
      ∑ l ∈ range (c.h+1), (c.h.choose l:ℚ) *
        selected ((c.p:ℚ)/c.d) 2 c.n w (Mix.unitPrice (volume c) v.P l) := by
    rw [charge,End.castSum,mul_sum]
    apply sum_congr rfl
    intro l _
    rw [Nat.cast_mul,pick_eq _ _ _ _ _ _ (volume c) _ ok.hd
      (le_trans (Nat.le_add_left _ _) ok.fit) hl]
    rw [mul_left_comm]
    rfl
  rw [flood,pick_eq _ _ _ _ _ _ (volume c) _ ok.hd le_rfl hl,eq,Q,quote,row]
  simp only [Mix.single, Mix.unitPrice,zero_add]
  have alg (d L a b w x z : ℚ) (h : 0 < L) :
      d*L*a + d*L*b + d*w*x = d*L*(a+b+(x/L-2*(z/L))*w)+d*(2*w*z) := by
    field_simp
    ring
  exact alg _ _ _ _ _ _ _ (by exact_mod_cast hl : 0 < (volume c:ℚ))

theorem paid (c : Rates) (v : Prices) (w x : ℕ) (ok : Valid c) (h : test c v w x = true) :
    Q c v w ≤ (x:ℚ)/c.U := by
  have hd := ok.hd
  have ha := ok.ha
  have hu := ok.hu
  have z : (flood c v w:ℚ) + charge c v w + (c.d:ℚ)^c.N*w*v.W ≤
      (c.d:ℚ)^c.N * ((c.A:ℚ)*x + 2*w*v.P 0 1) := by
    unfold test at h
    rw [decide_eq_true_eq] at h
    exact_mod_cast h
  rw [expand _ _ _ ok,mul_add] at z
  have y := le_of_add_le_add_right z
  rw [volume,Nat.cast_mul,←mul_assoc, mul_assoc] at y
  have e := (mul_le_mul_iff_right₀ (by positivity : 0 < (c.d:ℚ)^c.N)).mp
    (show (c.d:ℚ)^c.N * ((c.A:ℚ)*c.U*Q c v w) ≤ (c.d:ℚ)^c.N * (c.A*x:ℚ) by
      simpa only [mul_assoc] using y)
  rw [mul_assoc] at e
  have g := (mul_le_mul_iff_right₀ (by positivity : 0 < (c.A:ℚ))).mp e
  exact (le_div_iff₀ (by positivity)).mpr (by simpa [mul_comm] using g)

#print axioms paid
end Uniform2754.ChainCompact.Selection
