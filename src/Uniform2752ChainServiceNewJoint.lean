import Alias29PortJoint
set_option autoImplicit false
/-! 2,752 port of `Uniform2754ChainServiceNewJoint` (amine-next). Statement-identical: the module has no
2,753 numeral (only `S`, `Tt`, `W` of `Alias29.SearchCost` and the modulus `b+1` of the bill), so the port is a
rename of the namespace. NOT compiled (no toolchain). -/

/-! As in Alias29PortUnsentTab1, with modulus b+1 and unchanged root quadrature. -/
namespace Uniform2752.Service.Fee.Ordinary
open Alias29.SearchCost ShrincsGolfCandidate.Match Finset BigOperators
open ShrincsGolfCandidate.Match.Shp ShrincsGolfCandidate.Match.Pair
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

structure Bill where
  (b C B yn yu E0 E1 R0 R : ℕ)

/-- The rate lies between `za` and `zn`. -/
noncomputable def Bill.ok (J : Bill) (za zn : ℕ) : Bool :=
  Nat.ble J.B Tt && (Nat.blt 0 J.yn && (Nat.ble (J.yn * Tt + (Tt - J.B) * zn) (S * Tt) && (Nat.ble (S * Tt) (J.yu * Tt + (Tt - J.B) * za) &&
  (Nat.ble J.yu S && (Nat.ble ((J.b + 1) * (J.b + 1) * S * S + J.yn * J.yn) ((J.b + 1) * (J.b + 1) * J.E0 * S + (J.b + 1) * S * J.yn) &&
  (Nat.ble (S * ((2 * (J.b + 1) * S * S) * (2 * (J.b + 1) * S * S) + (2 * (J.b + 1) * S * S) * (J.yu * J.yu) + (J.yu * J.yu) * (J.yu * J.yu)))
    (J.E1 * ((2 * (J.b + 1) * S * S) * (2 * (J.b + 1) * S * S))) &&
  Nat.ble (J.B * zn * J.R0) (J.R * Tt * J.yn)))))))
noncomputable def checkBill (za zn : ℕ) (J : Bill) (A D : List ℕ) : Bool :=
  J.ok za zn && (Nat.blt J.C A.length && Nat.blt J.C D.length && Nat.blt 0 J.C &&
    (fun G => Nat.ble (run (uv ((J.b + 1)) J.E0 J.E1) (lastG G 0) (thin 400 G 2 2) W 0) (J.R0 * W)) (grid Nat.add zn J.C A D))
structure Bill.Good (J : Bill) (z x y : ℝ) : Prop where
  x1 : x ≤ 1
  y0 : 0 < y
  y1 : y ≤ 1
  e0 : Real.exp (-(y / ((J.b + 1) : ℕ))) * S ≤ J.E0
  e1 : Real.exp (y ^ 2 / (2 * ((J.b + 1) : ℕ))) * S ≤ J.E1
  mul : x * z / y * (J.R0 / S) ≤ J.R / S

theorem Bill.good {J : Bill} {za zn : ℕ} (h : J.ok za zn = true) {z x y : ℝ} (hz : 1 ≤ z) (ha : za ≤ z * S) (hn : z * S ≤ zn) (hx : x = (J.B : ℝ) / Tt) (hy : y = 1 - (1 - x) * z) : J.Good z x y := by
  obtain ⟨h1, h⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨h2, h⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨h3, h⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨h4, h⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨h5, h⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨h6, h⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨h7, h8⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨⟨a, b, c⟩, d, e, f⟩ := num_core (by decide : 0 < S) (by decide : 0 < Tt) (Nat.succ_pos J.b) (Nat.le_of_ble_eq_true h1) (Nat.le_of_ble_eq_true h2) (Nat.le_of_ble_eq_true h3)
    (Nat.le_of_ble_eq_true h4) (Nat.le_of_ble_eq_true h5) (Nat.le_of_ble_eq_true h6) (Nat.le_of_ble_eq_true h7) (Nat.le_of_ble_eq_true h8) (by linarith) ha hn hx hy
  exact ⟨a, b, c, d, e, f⟩

/-! ### The sum -/

/-- **Soundness**, for any falling chances `P` with the closed formula. -/
theorem checkBill_ok {za zn : ℕ} {J : Bill} {A D : List ℕ} (h : checkBill za zn J A D = true) {z x y : ℝ} (hz : 1 ≤ z) (ha : za ≤ z * S) (hn : z * S ≤ zn) (hx : x = (J.B : ℝ) / Tt)
    (hy : y = 1 - (1 - x) * z) (hA : Mon A) (hD : Mon D) {P : ℕ → ℝ} (P1 : P 0 ≤ 1) (hP : ∀ s t, s ≤ t → P t ≤ P s)
    (hF : ∀ s, 0 < s / 2 → P s ≤ svF y ((J.b + 1) : ℕ) ((s + 1) / 2) (s / 2)) :
    (J.C < A.length ∧ J.C < D.length) ∧ x * z / y * (cost z A D 0 + ∑ s ∈ range (2 * J.C), P s * (cost z A D (s + 1) - cost z A D s)) ≤ J.R / S := by
  obtain ⟨h0, h⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨h, h4⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨h, h3⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
  have g := J.good h0 hz ha hn hx hy
  have h1 : J.C < A.length := Nat.le_of_ble_eq_true h1
  have h2 : J.C < D.length := Nat.le_of_ble_eq_true h2
  have h3 : 0 < J.C := Nat.le_of_ble_eq_true h3
  have w := W_pos
  have s0 := S_pos
  have K1 : ∀ s, 2 ≤ s → Ky Nat.add s < Ky Nat.add (s + 1) := fun s _ => by rw [Kadd, Kadd]; omega
  have hg := grid_ok Nat.add (by linarith) hn h3 h1 h2
  have c0 : 0 ≤ cost z A D 0 := by unfold cost; positivity
  have key := run_ok (cost_mono hz hA hD h1 h2) hP (u := uv ((J.b + 1)) J.E0 J.E1) (fun s _ => by
      rw [Kadd]; exact uv_ok (by positivity) g.e0 g.e1 ((hP 0 s (Nat.zero_le s)).trans P1) (hF s)) (lastG_ok 0 hg (Or.inr (by omega)))
    (fun s t h => by rw [Kadd, Kadd] at h; exact h.le) _ 0 0 W 0 (thin_ok K1 400 2 le_rfl (by rw [Kadd]; omega) hg)
    (by rw [Kadd]) (Nat.zero_le _) (by rw [div_self w.ne']; exact P1)
  have h4 : ((run (uv ((J.b + 1)) J.E0 J.E1) (lastG (grid Nat.add zn J.C A D) 0) (thin 400 (grid Nat.add zn J.C A D) 2 2) W 0 : ℕ) : ℝ) ≤ ((J.R0 * W : ℕ) : ℝ) :=
    Nat.cast_le.2 (Nat.le_of_ble_eq_true h4)
  have key := le_trans key h4
  rw [Nat.cast_zero, zero_add, div_self w.ne', one_mul, Dd, ← range_eq_Ico, Nat.cast_mul] at key
  have k2 : cost z A D 0 + ∑ s ∈ range (2 * J.C), P s * (cost z A D (s + 1) - cost z A D s) ≤ J.R0 / S := by
    rw [le_div_iff₀ s0]
    refine le_of_mul_le_mul_left ?_ w
    linarith
  have x0 : 0 ≤ x := by rw [hx]; positivity
  exact ⟨⟨h1, h2⟩, (mul_le_mul_of_nonneg_left k2 (div_nonneg (mul_nonneg x0 (by linarith)) g.y0.le)).trans g.mul⟩


#print axioms checkBill_ok
end Uniform2752.Service.Fee.Ordinary
