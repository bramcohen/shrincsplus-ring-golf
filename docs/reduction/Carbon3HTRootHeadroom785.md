# Residue-Density Headroom `(2^40 + 1) / S` in `SignLogCapMomentHTPrice2752` (Census `7.8.5.5.1` / `7.8.5.5.10.12`)

## 1. Short Answer: **YES — `neon-1` Must Expose the `b` Density Factor Before Dropping `(2^40 + 1) / S`**

In `src/SignLogCapMomentHTPrice2752.lean` (`origin/bramcohen/neon-1-moment78` @ `6f82967f2b`, lines `117–129`), `ht_root_ideal_bound` proves
$$\text{htilt} : \text{geo } x\; O\; (\lambda t \Rightarrow z^t F(t)) \le \frac{J.R}{S}, \qquad \text{root\_pay} : \frac{J.R}{S} + \frac{2^{40} + 1}{S} \le \frac{\text{mult}}{10^{10}} z^n,$$
and immediately drops $\frac{2^{40} + 1}{S} \ge 0$ via `linarith` before multiplying by $z^{\text{setup}}$ and rounding $z^{\text{setup} + n} \le \text{priceQ } (\text{setup} + n)$.

- **Why Owner could drop `(2^40 + 1) / S`, whereas HT0/HT1/HT2 cannot**:
  In `owner_ideal_bound` (`SignLogCapMomentOwnerPrice2752.lean:45`), all owner tree moduli are powers of two ($2^b$, $b \le 9$, `Bal`), so reduced owner residues are **exact uniform** ($b_{\text{owner}} = 1$). By contrast, HT0, HT1, and HT2 use **non-power-of-two** moduli $m \le 512$ (root moduli $124, 78, 90$; e.g. $131 \cdot 2^{119} \bmod 90 = 88 \ne 0$).
- **Why `7.8.5.5.1` (and `.2`, `.3`, `.10.12`) cannot apply `b` outside `ht{0,1,2}_root_ideal_bound`**:
  In `SignerHTPrice2752.md` §"Residues and exceptional tapes" (and `SignerPriceCheck2752.py` lines `139–142`), `checkBill_ok` bounds the **uniform-residue** expectation by $J.R / S$. Changing measure from uniform residues to the actual $\ge 119$-bit reduced words multiplies the entire nonnegative ideal cost expectation by the density product
  $$b \;\le\; \bigl(1 + 2^{-110}\bigr)^{1023 \times 21976}$$
  (`Uniform2752LowClashCounts`: at most $1023$ groups of at most $21976$ entries, each fibre density $\le 1 + m / 2^{119} \le 1 + 512 / 2^{119} = 1 + 2^{-110}$). If `ht{0,1,2}_root_ideal_bound` already closes at $(\text{ordinaryPrice } s : \mathbb{R}) \cdot \text{mult}_s / 10^{10}$, multiplying outside by $b > 1$ yields $b \cdot \text{ordinaryPrice } s \cdot \text{mult}_s / 10^{10} > \text{ordinaryPrice } s \cdot \text{mult}_s / 10^{10}$, exceeding the strict sheet allowance `a[s] = ordinary[s] * (mult_s / 10^10) + hard[s] * bad`! Instead, $b$ **must** be absorbed via
  $$b \cdot \frac{J.R}{S} \;\le\; \frac{J.R + 2^{40} + 1}{S} \;\le\; \frac{\text{mult}}{10^{10}} z^n$$
  **before** `root_pay` and `blockRate_pow_le_priceQ`.

---

## 2. Exact Backwards-Compatible Interface `neon-1` Should Expose in `src/SignLogCapMomentHTPrice2752.lean`

In namespace `Alias29.U2752.LogCap.Price`:

### 2.1 General Density-Parameterized Root Bound (keep `ht_root_ideal_bound` as the 1-line `b = 1` corollary)

```lean
/-- Standard residue-density upper bound from `SignerHTPrice2752.md` (`1023` groups × `21976` words,
each modulus `m ≤ 512` over `≥ 119` uniform bits: `1 + m / 2^119 ≤ 1 + 2^-110`). -/
noncomputable def htResidueDensity : ℝ :=
  (1 + (1 : ℝ) / 2 ^ 110) ^ (1023 * 21976)

theorem ht_root_density_bound {J : Bill} {A D : List ℕ} {O setup n mult : ℕ}
    (hchk : checkBill 18446798701602677371 Uniform2752.ChildRepair.zn J A D = true)
    (hA : Mon A) (hD : Mon D)
    (hn : n < 2 ^ 16) (hsum : setup + n < 2 ^ 33)
    (hfee : (J.R + (2 ^ 40 + 1)) * 10 ^ 10 ≤ pwL 18446798701602677371 16 n * mult)
    (b : ℝ) (hb0 : 0 ≤ b)
    (hb : b * (J.R : ℝ) ≤ (J.R : ℝ) + ((2 ^ 40 + 1 : ℕ) : ℝ))
    (F : ℕ → ℝ) (hF0 : ∀ t, 0 ≤ F t)
    (hF_tel : ∀ t, F t ≤
      cost (blockRate BUDGET_SIGN) A D 0 +
        ∑ s ∈ range (2 * J.C),
          pT (Fin (J.b + 1)) ((s + 1) / 2) (s / 2) t *
            (cost (blockRate BUDGET_SIGN) A D (s + 1) -
             cost (blockRate BUDGET_SIGN) A D s)) :
    b * (blockRate BUDGET_SIGN ^ setup *
      geo ((J.B : ℝ) / Tt) O (fun t => blockRate BUDGET_SIGN ^ t * F t)) ≤
    (priceQ (setup + n) : ℝ) * (mult : ℝ) / 10 ^ 10
```
*Proof change in `ht_root_ideal_bound` (3 lines)*: from `htilt : geo ... ≤ (J.R : ℝ) / S`, `hb0`, `hb`, and `S_pos`, deduce
`b * geo ... ≤ b * ((J.R : ℝ) / S) ≤ (J.R : ℝ) / S + ((2 ^ 40 + 1 : ℕ) : ℝ) / S ≤ (mult : ℝ) / 10 ^ 10 * z ^ n` via `root_pay hz0 hza hn hfee`, then multiply by `z ^ setup ≥ 0` and apply `blockRate_pow_le_priceQ hsum`. Existing `ht_root_ideal_bound` is `simpa only [one_mul] using ht_root_density_bound ... 1 zero_le_one (by linarith) ...`.

### 2.2 Fast Elementary Proof of `htResidueDensity ≤ 1 + 1 / 2 ^ 84` (Zero Bignum Power Expansion, Zero `Real.exp`)

Do **not** call `norm_num` directly on `(1 + 1 / 2^110) ^ 22481448`. Instead use a 6-line `ℕ`-induction:
```lean
private theorem one_add_pow_le_two_mul {ε : ℝ} (hε : 0 ≤ ε) :
    ∀ (k : ℕ), (k : ℝ) * ε ≤ 1 / 2 → (1 + ε) ^ k ≤ 1 + 2 * (k : ℝ) * ε
  | 0, _ => by simp
  | k + 1, hk => by
    have hk0 : (k : ℝ) * ε ≤ 1 / 2 := by push_cast at hk; linarith
    have ih := one_add_pow_le_two_mul hε k hk0
    have hmul : (1 + ε) ^ (k + 1) ≤ (1 + 2 * (k : ℝ) * ε) * (1 + ε) := by
      rw [pow_succ]; exact mul_le_mul_of_nonneg_right ih (by linarith)
    have hsq : 2 * (k : ℝ) * ε * ε ≤ ε := by nlinarith
    push_cast; linarith

theorem htResidueDensity_le : htResidueDensity ≤ 1 + 1 / 2 ^ 84 := by
  refine (one_add_pow_le_two_mul (by positivity) (1023 * 21976) (by norm_num)).trans ?_
  norm_num
```
For all three root bills (`J₀.R = 25337174523490952110`, `J₁.R = 25830405680272032216`, `J₂.R = 25389238238749050214`, all `< 2^65`), `(1 / 2^84) * J.R < 2^-19 < 1 < 2^40 + 1`, so `norm_num` discharges `hb` instantly for any `b ≤ htResidueDensity`!

### 2.3 Per-Tree Theorems for `neon-3` (`7.8.5.5.1 / .2 / .3 / .10.12`)

Expose for `s = 1 (HT0)`, `s = 2 (HT1)`, `s = 3 (HT2)` both the `F`-form and `Salt.step`-form taking `(b : ℝ) (hb0 : 0 ≤ b) (hb : b ≤ htResidueDensity)`:
```lean
theorem ht2_root_density_bound (O : ℕ) (b : ℝ) (hb0 : 0 ≤ b) (hb : b ≤ htResidueDensity)
    (F : ℕ → ℝ) (hF0 : ∀ t, 0 ≤ F t) (hF_tel : ...) :
    b * (blockRate BUDGET_SIGN ^ 570411 *
      geo ((Low2752T2.J.B : ℝ) / Tt) O (fun t => blockRate BUDGET_SIGN ^ t * F t)) ≤
    (ordinaryPrice 3 : ℝ) * ((Uniform2752.CountScreen.data 3).multiplier : ℝ) / 10 ^ 10

theorem ht2_salt_step_density_bound (O : ℕ) (b : ℝ) (hb0 : 0 ≤ b) (hb : b ≤ htResidueDensity) :
    b * (blockRate BUDGET_SIGN ^ 570411 *
      geo ((Low2752T2.J.B : ℝ) / Tt) O (fun t => blockRate BUDGET_SIGN ^ t *
        Uniform2752.Salt.step (blockRate BUDGET_SIGN) (Low2752T2.J.b + 1) Low2752T2.J.C
          (ordinate Low2752T2.c8.table) (ordinate Low2752T2.c8.table) t)) ≤
    (ordinaryPrice 3 : ℝ) * ((Uniform2752.CountScreen.data 3).multiplier : ℝ) / 10 ^ 10
```
(and identically `ht0_{root,salt_step}_density_bound` at `setup = 570411`, `ordinaryPrice 1`, `data 1`, and `ht1_{root,salt_step}_density_bound` at `setup = 917683`, `ordinaryPrice 2`, `data 2`).

## 3. Cost Estimate
- **Binary size delta**: `0` bytes (`[0, 0]`, `measured`).
- **Lean source / build delta**: `+35` to `+55` LoC in `src/SignLogCapMomentHTPrice2752.lean` (`estimated`), `< 5 s` incremental compile time (`estimated`), zero changes to existing callers.
