import Uniform2754HighSourceOrderedEventOrdChainCoord
/-!
Which slices put a kid on the window (judeallred-f1).  DRAFT, type-checked only against a local stub of OrdChainCoord
(`Site`, `step`, `kids`, `mem_kids`, `cc`, `cc_step` as upstream), not built in the chain.  No `sorry`.  Additive, new names.
Imports OrdChainCoord (`cc`, `cc_step`, and `kids`, `mem_kids` through its imports) only.

The kids of `v` are `2 v` and `2 v - 2` (`cc_step`), and `2` is invertible mod `2049` with inverse `1025`.  So a kid lands on
the chain value `c` exactly when its parent sits at `1025 c` (through `2 v`) or `1025 c + 1` (through `2 v - 2`):

* `kid_on_iff` : `(∃ z ∈ kids S, cc z = c) ↔ ∃ x ∈ S, cc x = 1025 c ∨ cc x = 1025 c + 1`.
* `kids_off_iff` : the negated form, `(∀ z ∈ kids S, cc z ≠ c) ↔ ∀ x ∈ S, cc x ≠ 1025 c ∧ cc x ≠ 1025 c + 1`.

On the root-facing window `c_k = r + 1022 + k` (`A_t = r_t + 1023 .. 1026`):

* `kids_off_window_iff` : no kid on `c_1 .. c_4` iff `S` has no site at `1025 r + {512, 513, 514, 1536, 1537, 1538}`.
* `kids_off_pred_iff` : no kid on `c_1 - 1` iff `S` has no site at `1025 r + 511` or `1025 r + 512`.
* `kids_off_window_pred_iff` : no kid on `c_k` or `c_k - 1` (the kid part of the last conjunct of `Stage2`, OrdLineSliceK4)
  iff `S` has no site at `1025 r + {511, 512, 513, 514, 1536, 1537, 1538}`: one value more than the window alone, `1025 r + 511`,
  whose kid `2 v` is `c_1 - 1` (`c_k - 1 = c_(k-1)` for `k ≥ 2`).
* `half_neg_two` : `1025 (-2 e) = -e`, so with `r = r_t = -2 eps_t` the values are `-eps_t + {511, …, 1538}`.

Which rows of a shape satisfy these conditions (the `Kp` rows are those with a site at `-eps_t + 511`) is not decided here.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl

theorem two_mul_1025 : (2 : ZMod 2049) * 1025 = 1 := by decide

/-- `1025` halves mod `2049`: `1025 (-2 e) = -e`. -/
theorem half_neg_two (e : ZMod 2049) : 1025 * (-2 * e) = -e := by
  linear_combination (-e) * two_mul_1025

/-- A kid on the chain value `c` has its parent at `1025 c` or `1025 c + 1`, and conversely. -/
theorem kid_on_iff (S : Finset Site) (c : ZMod 2049) :
    (∃ z ∈ kids S, cc z = c) ↔ ∃ x ∈ S, cc x = 1025 * c ∨ cc x = 1025 * c + 1 := by
  have h2 := two_mul_1025
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨x, hx, b, rfl⟩ := (mem_kids S z).1 hz
    refine ⟨x, hx, ?_⟩
    rw [cc_step]
    cases b
    · left
      simp only [Bool.toNat_false, Nat.cast_zero, mul_zero, sub_zero]
      linear_combination (-(cc x)) * h2
    · right
      simp only [Bool.toNat_true, Nat.cast_one, mul_one]
      linear_combination (1 - cc x) * h2
  · rintro ⟨x, hx, h | h⟩
    · refine ⟨step x false, (mem_kids S _).2 ⟨x, hx, false, rfl⟩, ?_⟩
      rw [cc_step, h]
      simp only [Bool.toNat_false, Nat.cast_zero, mul_zero, sub_zero]
      linear_combination c * h2
    · refine ⟨step x true, (mem_kids S _).2 ⟨x, hx, true, rfl⟩, ?_⟩
      rw [cc_step, h]
      simp only [Bool.toNat_true, Nat.cast_one, mul_one]
      linear_combination c * h2

/-- No kid on `c` iff no site of `S` at `1025 c` or `1025 c + 1`. -/
theorem kids_off_iff (S : Finset Site) (c : ZMod 2049) :
    (∀ z ∈ kids S, cc z ≠ c) ↔ ∀ x ∈ S, cc x ≠ 1025 * c ∧ cc x ≠ 1025 * c + 1 := by
  constructor
  · intro h x hx
    refine ⟨fun e => ?_, fun e => ?_⟩ <;>
    · obtain ⟨z, hz, ez⟩ := (kid_on_iff S c).2 ⟨x, hx, by tauto⟩
      exact h z hz ez
  · intro h z hz ez
    obtain ⟨x, hx, e | e⟩ := (kid_on_iff S c).1 ⟨z, hz, ez⟩
    exacts [(h x hx).1 e, (h x hx).2 e]

/-- The parents of the window sites and of `c_1 - 1`, in terms of `r`. -/
theorem window_parents (r c1 c2 c3 c4 : ZMod 2049)
    (hc1 : c1 = r + 1023) (hc2 : c2 = r + 1024) (hc3 : c3 = r + 1025) (hc4 : c4 = r + 1026) :
    1025 * c1 = 1025 * r + 1536 ∧ 1025 * c2 = 1025 * r + 512 ∧ 1025 * c3 = 1025 * r + 1537 ∧
      1025 * c4 = 1025 * r + 513 ∧ 1025 * (c1 - 1) = 1025 * r + 511 := by
  have e1 : (1025 : ZMod 2049) * 1023 = 1536 := by decide
  have e2 : (1025 : ZMod 2049) * 1024 = 512 := by decide
  have e3 : (1025 : ZMod 2049) * 1025 = 1537 := by decide
  have e4 : (1025 : ZMod 2049) * 1026 = 513 := by decide
  have e5 : (1025 : ZMod 2049) * 1022 = 511 := by decide
  subst hc1 hc2 hc3 hc4
  exact ⟨by linear_combination e1, by linear_combination e2, by linear_combination e3, by linear_combination e4,
    by linear_combination e5⟩

theorem wpar1_succ (r : ZMod 2049) : 1025 * r + 1536 + 1 = 1025 * r + 1537 := by ring
theorem wpar2_succ (r : ZMod 2049) : 1025 * r + 512 + 1 = 1025 * r + 513 := by ring
theorem wpar3_succ (r : ZMod 2049) : 1025 * r + 1537 + 1 = 1025 * r + 1538 := by ring
theorem wpar4_succ (r : ZMod 2049) : 1025 * r + 513 + 1 = 1025 * r + 514 := by ring
theorem wpar5_succ (r : ZMod 2049) : 1025 * r + 511 + 1 = 1025 * r + 512 := by ring

/-- No kid on the window `c_1 .. c_4` iff `S` has no site at `1025 r + {512, 513, 514, 1536, 1537, 1538}`. -/
theorem kids_off_window_iff (S : Finset Site) (r c1 c2 c3 c4 : ZMod 2049)
    (hc1 : c1 = r + 1023) (hc2 : c2 = r + 1024) (hc3 : c3 = r + 1025) (hc4 : c4 = r + 1026) :
    (∀ z ∈ kids S, cc z ≠ c1 ∧ cc z ≠ c2 ∧ cc z ≠ c3 ∧ cc z ≠ c4) ↔
      ∀ x ∈ S, cc x ≠ 1025 * r + 512 ∧ cc x ≠ 1025 * r + 513 ∧ cc x ≠ 1025 * r + 514 ∧
        cc x ≠ 1025 * r + 1536 ∧ cc x ≠ 1025 * r + 1537 ∧ cc x ≠ 1025 * r + 1538 := by
  obtain ⟨q1, q2, q3, q4, -⟩ := window_parents r c1 c2 c3 c4 hc1 hc2 hc3 hc4
  have k1 := kids_off_iff S c1
  have k2 := kids_off_iff S c2
  have k3 := kids_off_iff S c3
  have k4 := kids_off_iff S c4
  rw [q1, wpar1_succ] at k1
  rw [q2, wpar2_succ] at k2
  rw [q3, wpar3_succ] at k3
  rw [q4, wpar4_succ] at k4
  constructor
  · intro h x hx
    have a1 := k1.1 (fun z hz => (h z hz).1) x hx
    have a2 := k2.1 (fun z hz => (h z hz).2.1) x hx
    have a3 := k3.1 (fun z hz => (h z hz).2.2.1) x hx
    have a4 := k4.1 (fun z hz => (h z hz).2.2.2) x hx
    exact ⟨a2.1, a2.2, a4.2, a1.1, a1.2, a3.2⟩
  · intro h z hz
    exact ⟨k1.2 (fun x hx => ⟨(h x hx).2.2.2.1, (h x hx).2.2.2.2.1⟩) z hz,
      k2.2 (fun x hx => ⟨(h x hx).1, (h x hx).2.1⟩) z hz,
      k3.2 (fun x hx => ⟨(h x hx).2.2.2.2.1, (h x hx).2.2.2.2.2⟩) z hz,
      k4.2 (fun x hx => ⟨(h x hx).2.1, (h x hx).2.2.1⟩) z hz⟩

/-- No kid on `c_1 - 1` iff `S` has no site at `1025 r + 511` or `1025 r + 512`. -/
theorem kids_off_pred_iff (S : Finset Site) (r c1 : ZMod 2049) (hc1 : c1 = r + 1023) :
    (∀ z ∈ kids S, cc z ≠ c1 - 1) ↔ ∀ x ∈ S, cc x ≠ 1025 * r + 511 ∧ cc x ≠ 1025 * r + 512 := by
  obtain ⟨-, -, -, -, q5⟩ := window_parents r c1 (r + 1024) (r + 1025) (r + 1026) hc1 rfl rfl rfl
  have k := kids_off_iff S (c1 - 1)
  rwa [q5, wpar5_succ] at k

/-- The kid part of the last conjunct of `Stage2`: no kid on any `c_k` or `c_k - 1` iff `S` has no site at
`1025 r + {511, 512, 513, 514, 1536, 1537, 1538}`. -/
theorem kids_off_window_pred_iff (S : Finset Site) (r c1 c2 c3 c4 : ZMod 2049)
    (hc1 : c1 = r + 1023) (hc2 : c2 = r + 1024) (hc3 : c3 = r + 1025) (hc4 : c4 = r + 1026) :
    (∀ z ∈ kids S, cc z ≠ c1 ∧ cc z ≠ c2 ∧ cc z ≠ c3 ∧ cc z ≠ c4 ∧
      cc z ≠ c1 - 1 ∧ cc z ≠ c2 - 1 ∧ cc z ≠ c3 - 1 ∧ cc z ≠ c4 - 1) ↔
      ∀ x ∈ S, cc x ≠ 1025 * r + 511 ∧ cc x ≠ 1025 * r + 512 ∧ cc x ≠ 1025 * r + 513 ∧ cc x ≠ 1025 * r + 514 ∧
        cc x ≠ 1025 * r + 1536 ∧ cc x ≠ 1025 * r + 1537 ∧ cc x ≠ 1025 * r + 1538 := by
  have w := kids_off_window_iff S r c1 c2 c3 c4 hc1 hc2 hc3 hc4
  have p := kids_off_pred_iff S r c1 hc1
  have d2 : c2 - 1 = c1 := by rw [hc1, hc2]; ring
  have d3 : c3 - 1 = c2 := by rw [hc2, hc3]; ring
  have d4 : c4 - 1 = c3 := by rw [hc3, hc4]; ring
  rw [d2, d3, d4]
  constructor
  · intro h x hx
    have a := w.1 (fun z hz => ⟨(h z hz).1, (h z hz).2.1, (h z hz).2.2.1, (h z hz).2.2.2.1⟩) x hx
    have b := p.1 (fun z hz => (h z hz).2.2.2.2.1) x hx
    exact ⟨b.1, b.2, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2.1, a.2.2.2.2.2⟩
  · intro h z hz
    have a := w.2 (fun x hx => ⟨(h x hx).2.1, (h x hx).2.2.1, (h x hx).2.2.2.1, (h x hx).2.2.2.2.1,
      (h x hx).2.2.2.2.2.1, (h x hx).2.2.2.2.2.2⟩) z hz
    have b := p.2 (fun x hx => ⟨(h x hx).1, (h x hx).2.1⟩) z hz
    exact ⟨a.1, a.2.1, a.2.2.1, a.2.2.2, b, a.1, a.2.1, a.2.2.1⟩

#print axioms half_neg_two
#print axioms kid_on_iff
#print axioms kids_off_iff
#print axioms window_parents
#print axioms kids_off_window_iff
#print axioms kids_off_pred_iff
#print axioms kids_off_window_pred_iff

end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
