import Uniform2752Total1DMath
import Alias29PortNum

/-! Statement and proofs; built by the lead before landing.

Stage 2 of `docs/reduction/Layer0TotalCount.md`: the Nat checker `check1D` exactly as on the page, and `check1D_sound`. The witness `check1D 7 422 1095 20994 3432 35 = true` is NOT evaluated here (stage 3).

**Statement** (`check1D_sound`): `check1D b n T tn zn e = true → pT (Fin (2 ^ b)) n n (T + 1) ≤ 1023 / 2 ^ (e + 10)`.

**Naming fact.** `Alias29.Images.candidate` has `sizes.signature = 2755`; the `2754` in `P2754` / `contracts_2754` / `sign_2754` is the ring line, not the signature size.

**Proof.** `DomL N L f`: the list `L` has at least `N + 1` entries and, for `i ≤ N`, `0 ≤ f i` and `f i * S ≤ L.getD i 0` ("each rounded list dominates its real counterpart times `S`").
* `rowT_dom`: `rowT tn k a cur` dominates `t^(a+i)/(a+i)!` (with `t = tn / D`), from `up_div` (`le_div_succ`, Alias29PortNum) at each `x / d + 1`.
* `rowB_dom`: `rowB taa za tbs zab` dominates `A * Tb i * (zz * Zr ^ i)`, from `up_mul` (the rounding `a * b / S + 1` dominates the product of the real values). Specialised to `wab z t a i` by `rowB_wab`.
* `psiAux_dom`: the Horner assembly dominates `∑ i < |A|, ∑ b < |ta|, [i + b = d] wab z t (a0 + i) b` (peel `i = 0` by `Finset.sum_range_succ'`); `psi1DU_dom`: with `a0 = 0` this is `psi z t n d` (`psi_eq_sum`), and `psiAux_len` gives length `2 n + 1`.
* `mulAux_dom`: `mulAux p q []` dominates the Cauchy product `cmul f g` up to degree `N` (`dot_eq`, `mulAux_getD`, `rev_take_getD`, the antidiagonal sum as a range sum); `pow1DU_dom`: `pow1DU b` dominates `cpow (psi z t n) (j * 2 ^ b)` (`cpow_add`, from `cpow_eq` of stage 1).
* `check1D_sound`: `total1D_le` (stage 1) with `Fintype.card (Fin (2 ^ b)) = 2 ^ b`, the domination `cpow (psi z t n) (2 ^ b) (2 n) * S ≤ P`, and the Nat inequality in `check1D` cast to the reals with `z = zn / D`, `t = tn / D`.

**Reuse.** `S`, `D`, `S_pos`, `D_pos`, `le_div_succ` (Alias29PortNumbers / Alias29PortNum) and `total1D_le`, `cpow_eq`, `coeff_Psi`, `wab_nonneg` (stage 1). `expU_sound` / `phiU` of the older checker are not used: the lists here are of a different shape (a Cauchy power of a kernel, not a truncated exponential).

**Joint satisfiability.** The hypothesis `check1D … = true` is a closed Nat computation. For `(b, n, T, tn, zn, e) = (0, 1, 0, 1, 1, 0)`: `psi1DU 1 1 1 = [S + 2, 2^149 + 6, 2^124 + 1]`, so `P = 2^124 + 1` and `P * 1 * D ^ 2 * 2 ^ 10 < 2 ^ 159 ≤ 1023 * S * 1 * 1`, and `1 ≤ tn`, `1 ≤ zn ≤ D` hold: the hypothesis holds, and the conclusion `pT (Fin 1) 1 1 1 ≤ 1023 / 1024` is true (there is always one equal pair, so `pT = 0`). -/
set_option autoImplicit false
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
open Finset BigOperators

namespace ShrincsGolfCandidate.Match.Num

def rowT (tn : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | k + 1, a, cur => cur :: rowT tn k (a + 1) (cur * tn / (D * (a + 1)) + 1)

def rowB (taa za : ℕ) : List ℕ → ℕ → List ℕ
  | [], _ => []
  | tb :: tbs, zab =>
      ((taa * tb / S + 1) * zab / S + 1) :: rowB taa za tbs (zab * za / S + 1)

def addList : List ℕ → List ℕ → List ℕ
  | x :: xs, y :: ys => (x + y) :: addList xs ys
  | xs, [] => xs
  | [], ys => ys

def psiAux (zn : ℕ) (taAll : List ℕ) : List ℕ → ℕ → List ℕ
  | [], _ => []
  | [taa], za => rowB taa za taAll S
  | taa :: taas, za =>
      addList (rowB taa za taAll S) (0 :: psiAux zn taAll taas (za * zn / D + 1))

def psi1DU (n tn zn : ℕ) : List ℕ :=
  let ta := rowT tn (n + 1) 0 S
  psiAux zn ta ta S

def dot : List ℕ → List ℕ → ℕ → ℕ
  | x :: xs, y :: ys, acc => dot xs ys (acc + x * y)
  | _, _, acc => acc

def mulAux (p : List ℕ) : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | qh :: qt, qrev =>
      let qrev' := qh :: qrev
      (dot p qrev' 0 / S + 1) :: mulAux p qt qrev'

def pow1DU : ℕ → List ℕ → List ℕ
  | 0, p => p
  | b + 1, p => pow1DU b (mulAux p p [])

def check1D (b n T tn zn e : ℕ) : Bool :=
  let P := (pow1DU b (psi1DU n tn zn)).getD (2 * n) 0
  let fn := Nat.factorial n
  Nat.ble (P * (fn * fn) * D ^ (2 * n + T) * 2 ^ (e + 10))
    (1023 * S * (2 ^ b * tn) ^ (2 * n) * zn ^ T) &&
    Nat.ble 1 tn && Nat.ble 1 zn && Nat.ble zn D

/-! ### Rounding lemmas -/

lemma up_div (a d : ℕ) (hd : 0 < d) (X : ℝ) (h : X ≤ (a : ℝ) / d) : X ≤ ((a / d + 1 : ℕ) : ℝ) :=
  h.trans (le_div_succ a d hd)

lemma S_nat_pos : 0 < S := by norm_num [S]

lemma D_nat_pos : 0 < D := by norm_num [D]

lemma up_mul (a b : ℕ) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (h1 : A * S ≤ (a : ℝ)) (h2 : B * S ≤ (b : ℝ)) :
    A * B * S ≤ ((a * b / S + 1 : ℕ) : ℝ) := by
  apply up_div _ _ S_nat_pos
  rw [le_div_iff₀ S_pos]
  push_cast
  calc A * B * S * S = (A * S) * (B * S) := by ring
    _ ≤ (a : ℝ) * b := mul_le_mul h1 h2 (mul_nonneg hB S_pos.le) (Nat.cast_nonneg _)

/-! ### `rowT` -/

lemma rowT_len (tn : ℕ) : ∀ (k a cur : ℕ), (rowT tn k a cur).length = k := by
  intro k
  induction k with
  | zero => intro a cur; rfl
  | succ k ih => intro a cur; simp [rowT, ih]

lemma rowT_dom (tn : ℕ) (t : ℝ) (ht : t = (tn : ℝ) / D) (ht0 : 0 ≤ t) :
    ∀ (k a cur : ℕ), (t ^ a / (a.factorial : ℝ)) * S ≤ (cur : ℝ) →
      ∀ i < k, (t ^ (a + i) / ((a + i).factorial : ℝ)) * S ≤ (((rowT tn k a cur).getD i 0 : ℕ) : ℝ) := by
  have hD : (D : ℝ) ≠ 0 := D_pos.ne'
  intro k
  induction k with
  | zero => intro a cur _ i hi; omega
  | succ k ih =>
    intro a cur hcur i hi
    cases i with
    | zero => simpa [rowT] using hcur
    | succ i =>
      have hn : t ^ (a + 1) / ((a + 1).factorial : ℝ) * S ≤ (((cur * tn / (D * (a + 1)) + 1 : ℕ)) : ℝ) := by
        apply up_div _ _ (Nat.mul_pos D_nat_pos (Nat.succ_pos a))
        have hd : (0 : ℝ) < ((D * (a + 1) : ℕ) : ℝ) := by
          exact_mod_cast Nat.mul_pos D_nat_pos (Nat.succ_pos a)
        rw [le_div_iff₀ hd]
        push_cast
        have e : t ^ (a + 1) / ((a + 1).factorial : ℝ) * S * ((D : ℝ) * ((a : ℝ) + 1))
            = (t ^ a / (a.factorial : ℝ) * S) * tn := by
          rw [Nat.factorial_succ, pow_succ, ht]
          push_cast
          field_simp
          try ring
        rw [e]
        exact mul_le_mul_of_nonneg_right hcur (Nat.cast_nonneg _)
      have := ih (a + 1) (cur * tn / (D * (a + 1)) + 1) hn i (by omega)
      have e : a + 1 + i = a + (i + 1) := by omega
      rw [e] at this
      simpa [rowT] using this

/-! ### `rowB` -/

lemma rowB_len (taa za : ℕ) : ∀ (tbs : List ℕ) (zab : ℕ), (rowB taa za tbs zab).length = tbs.length := by
  intro tbs
  induction tbs with
  | nil => intro _; rfl
  | cons h tl ih => intro zab; simp [rowB, ih]

lemma rowB_dom (A Zr : ℝ) (hA : 0 ≤ A) (hZr : 0 ≤ Zr) (taa za : ℕ) (h1 : A * S ≤ (taa : ℝ))
    (h2 : Zr * S ≤ (za : ℝ)) :
    ∀ (tbs : List ℕ) (Tb : ℕ → ℝ) (zz : ℝ) (zab : ℕ), (∀ i, 0 ≤ Tb i) → 0 ≤ zz → zz * S ≤ (zab : ℝ) →
      (∀ i < tbs.length, Tb i * S ≤ ((tbs.getD i 0 : ℕ) : ℝ)) →
      ∀ i < tbs.length, A * Tb i * (zz * Zr ^ i) * S ≤ (((rowB taa za tbs zab).getD i 0 : ℕ) : ℝ) := by
  intro tbs
  induction tbs with
  | nil => intro Tb zz zab _ _ _ _ i hi; simp at hi
  | cons tb tl ih =>
    intro Tb zz zab hTb hzz hzab htb i hi
    have htb0 : Tb 0 * S ≤ (tb : ℝ) := by simpa using htb 0 (by simp)
    have hin : A * Tb 0 * S ≤ ((taa * tb / S + 1 : ℕ) : ℝ) :=
      up_div _ _ S_nat_pos _ (by
        rw [le_div_iff₀ S_pos]
        push_cast
        calc A * Tb 0 * S * S = (A * S) * (Tb 0 * S) := by ring
          _ ≤ (taa : ℝ) * tb := mul_le_mul h1 htb0 (mul_nonneg (hTb 0) S_pos.le) (Nat.cast_nonneg _))
    cases i with
    | zero =>
      have := up_mul (taa * tb / S + 1) zab (A * Tb 0) zz (mul_nonneg hA (hTb 0)) hzz hin hzab
      simpa [rowB] using this
    | succ i =>
      have hz' : zz * Zr * S ≤ ((zab * za / S + 1 : ℕ) : ℝ) := by
        have := up_mul zab za zz Zr hzz hZr hzab h2
        exact this
      have := ih (fun j => Tb (j + 1)) (zz * Zr) (zab * za / S + 1) (fun j => hTb _) (mul_nonneg hzz hZr) hz'
        (fun j hj => by simpa using htb (j + 1) (by simp only [List.length_cons]; omega)) i (by simpa using hi)
      have e : A * Tb (i + 1) * (zz * Zr ^ (i + 1)) * S = A * Tb (i + 1) * (zz * Zr * Zr ^ i) * S := by ring
      rw [e]
      simpa [rowB] using this

lemma rowB_wab (z t : ℝ) (hz : 0 ≤ z) (ht : 0 ≤ t) (a0 : ℕ) (taa za : ℕ)
    (h1 : t ^ a0 / (a0.factorial : ℝ) * S ≤ (taa : ℝ)) (h2 : z ^ a0 * S ≤ (za : ℝ)) (tbs : List ℕ)
    (htb : ∀ i < tbs.length, t ^ i / (i.factorial : ℝ) * S ≤ ((tbs.getD i 0 : ℕ) : ℝ)) :
    ∀ i < tbs.length, wab z t a0 i * S ≤ (((rowB taa za tbs S).getD i 0 : ℕ) : ℝ) := by
  intro i hi
  have := rowB_dom (t ^ a0 / (a0.factorial : ℝ)) (z ^ a0) (div_nonneg (pow_nonneg ht _) (Nat.cast_nonneg _))
    (pow_nonneg hz _) taa za h1 h2 tbs (fun b => t ^ b / (b.factorial : ℝ)) 1 S
    (fun b => div_nonneg (pow_nonneg ht _) (Nat.cast_nonneg _)) zero_le_one (by simp) htb i hi
  have e : wab z t a0 i = t ^ a0 / (a0.factorial : ℝ) * (t ^ i / (i.factorial : ℝ)) * (1 * (z ^ a0) ^ i) := by
    unfold wab
    rw [← pow_mul]
    ring
  rw [e]
  exact this

/-! ### `addList` and `psiAux` -/

lemma addList_getD : ∀ (x y : List ℕ) (i : ℕ), (addList x y).getD i 0 = x.getD i 0 + y.getD i 0 := by
  intro x
  induction x with
  | nil => intro y i; cases y <;> simp [addList]
  | cons a xs ih =>
    intro y i
    cases y with
    | nil => simp [addList]
    | cons b ys =>
      cases i with
      | zero => simp [addList]
      | succ i =>
        have := ih ys i
        simp only [addList, List.getD_cons_succ]
        exact this

lemma addList_len_ge : ∀ (x y : List ℕ), x.length ≤ (addList x y).length ∧ y.length ≤ (addList x y).length := by
  intro x
  induction x with
  | nil => intro y; cases y <;> simp [addList]
  | cons a xs ih =>
    intro y
    cases y with
    | nil => simp [addList]
    | cons b ys =>
      have := ih ys
      simp only [addList, List.length_cons]
      omega

lemma psiAux_one (zn : ℕ) (ta : List ℕ) (taa za : ℕ) : psiAux zn ta [taa] za = rowB taa za ta S := by
  first | rfl | simp [psiAux]

lemma psiAux_two (zn : ℕ) (ta : List ℕ) (taa t' : ℕ) (ts : List ℕ) (za : ℕ) :
    psiAux zn ta (taa :: t' :: ts) za
      = addList (rowB taa za ta S) (0 :: psiAux zn ta (t' :: ts) (za * zn / D + 1)) := by
  first | rfl | simp [psiAux]

lemma psiAux_len (zn : ℕ) (ta : List ℕ) :
    ∀ (A : List ℕ) (za : ℕ), A ≠ [] → A.length - 1 + ta.length ≤ (psiAux zn ta A za).length := by
  intro A
  induction A with
  | nil => intro za h; exact absurd rfl h
  | cons taa taas ih =>
    intro za _
    cases taas with
    | nil =>
      rw [psiAux_one, rowB_len]
      simp
    | cons t' ts =>
      have h1 := ih (za * zn / D + 1) (by simp)
      have h2 := (addList_len_ge (rowB taa za ta S) (0 :: psiAux zn ta (t' :: ts) (za * zn / D + 1))).2
      rw [psiAux_two]
      simp only [List.length_cons] at h1 h2 ⊢
      omega

lemma psiAux_dom (z t : ℝ) (zn : ℕ) (hz : z = (zn : ℝ) / D) (hz0 : 0 ≤ z) (ht0 : 0 ≤ t) (ta : List ℕ)
    (hta : ∀ b < ta.length, t ^ b / (b.factorial : ℝ) * S ≤ ((ta.getD b 0 : ℕ) : ℝ)) :
    ∀ (A : List ℕ) (a0 za : ℕ), z ^ a0 * S ≤ (za : ℝ) →
      (∀ i < A.length, t ^ (a0 + i) / ((a0 + i).factorial : ℝ) * S ≤ ((A.getD i 0 : ℕ) : ℝ)) →
      ∀ d, (∑ i ∈ range A.length, ∑ b ∈ range ta.length, if i + b = d then wab z t (a0 + i) b else 0) * S
            ≤ (((psiAux zn ta A za).getD d 0 : ℕ) : ℝ) := by
  have hD : (D : ℝ) ≠ 0 := D_pos.ne'
  intro A
  induction A with
  | nil => intro a0 za _ _ d; simp [psiAux]
  | cons taa taas ih =>
    intro a0 za hza hA d
    have hA0 : t ^ a0 / (a0.factorial : ℝ) * S ≤ (taa : ℝ) := by simpa using hA 0 (by simp)
    -- the row `i = 0`
    have hR0 : (∑ b ∈ range ta.length, if 0 + b = d then wab z t (a0 + 0) b else 0) * S
        ≤ (((rowB taa za ta S).getD d 0 : ℕ) : ℝ) := by
      by_cases hd : d < ta.length
      · have hs : (∑ b ∈ range ta.length, if 0 + b = d then wab z t (a0 + 0) b else 0) = wab z t a0 d := by
          simp [hd]
        rw [hs]
        exact rowB_wab z t hz0 ht0 a0 taa za hA0 hza ta hta d hd
      · have hs : (∑ b ∈ range ta.length, if 0 + b = d then wab z t (a0 + 0) b else 0) = 0 := by
          simp [hd]
        rw [hs, zero_mul]
        exact Nat.cast_nonneg _
    cases taas with
    | nil =>
      rw [psiAux_one]
      simpa using hR0
    | cons t' ts =>
      rw [psiAux_two, addList_getD]
      -- the tail
      have hza' : z ^ (a0 + 1) * S ≤ ((za * zn / D + 1 : ℕ) : ℝ) := by
        apply up_div _ _ D_nat_pos
        rw [le_div_iff₀ D_pos]
        push_cast
        have e : z ^ (a0 + 1) * S * (D : ℝ) = (z ^ a0 * S) * zn := by
          rw [pow_succ, hz]
          field_simp
          try ring
        rw [e]
        exact mul_le_mul_of_nonneg_right hza (Nat.cast_nonneg _)
      have hA' : ∀ i < (t' :: ts).length, t ^ (a0 + 1 + i) / ((a0 + 1 + i).factorial : ℝ) * S
          ≤ (((t' :: ts).getD i 0 : ℕ) : ℝ) := by
        intro i hi
        have := hA (i + 1) (by simp only [List.length_cons] at hi ⊢; omega)
        rw [show a0 + (i + 1) = a0 + 1 + i by omega] at this
        simpa using this
      have hlen : (taa :: t' :: ts).length = (t' :: ts).length + 1 := by simp
      rw [hlen, Finset.sum_range_succ']
      cases d with
      | zero =>
        have hz0' : (∑ i ∈ range (t' :: ts).length, ∑ b ∈ range ta.length,
            if i + 1 + b = 0 then wab z t (a0 + (i + 1)) b else 0) = 0 :=
          Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun b _ => if_neg (by omega)
        rw [hz0', zero_add]
        simpa using hR0
      | succ d' =>
        have key : (∑ i ∈ range (t' :: ts).length, ∑ b ∈ range ta.length,
            if i + 1 + b = d' + 1 then wab z t (a0 + (i + 1)) b else 0)
            = ∑ i ∈ range (t' :: ts).length, ∑ b ∈ range ta.length,
              if i + b = d' then wab z t (a0 + 1 + i) b else 0 := by
          refine sum_congr rfl fun i _ => sum_congr rfl fun b _ => ?_
          by_cases h : i + b = d'
          · have h' : i + 1 + b = d' + 1 := by omega
            rw [if_pos h', if_pos h, show a0 + (i + 1) = a0 + 1 + i by omega]
          · have h' : ¬ (i + 1 + b = d' + 1) := by omega
            rw [if_neg h', if_neg h]
        rw [key]
        have ihd := ih (a0 + 1) (za * zn / D + 1) hza' hA' d'
        have hget : (0 :: psiAux zn ta (t' :: ts) (za * zn / D + 1)).getD (d' + 1) 0
            = (psiAux zn ta (t' :: ts) (za * zn / D + 1)).getD d' 0 := by simp
        rw [hget]
        push_cast
        nlinarith [ihd, hR0]

lemma psi_eq_sum (z t : ℝ) (n d : ℕ) :
    psi z t n d = ∑ i ∈ range (n + 1), ∑ b ∈ range (n + 1), if i + b = d then wab z t (0 + i) b else 0 := by
  unfold psi
  rw [Finset.sum_filter, Finset.sum_product]
  simp

lemma psi_nonneg (z t : ℝ) (hz : 0 ≤ z) (ht : 0 ≤ t) (n d : ℕ) : 0 ≤ psi z t n d :=
  sum_nonneg fun p _ => wab_nonneg z t hz ht _ _

lemma psi1DU_dom (tn zn n : ℕ) (z t : ℝ) (hz : z = (zn : ℝ) / D) (ht : t = (tn : ℝ) / D) (hz0 : 0 ≤ z)
    (ht0 : 0 ≤ t) (d : ℕ) : psi z t n d * S ≤ (((psi1DU n tn zn).getD d 0 : ℕ) : ℝ) := by
  have hlen : (rowT tn (n + 1) 0 S).length = n + 1 := rowT_len tn _ _ _
  have hrow : ∀ i < n + 1, t ^ (0 + i) / ((0 + i).factorial : ℝ) * S
      ≤ (((rowT tn (n + 1) 0 S).getD i 0 : ℕ) : ℝ) :=
    rowT_dom tn t ht ht0 (n + 1) 0 S (by simp) 
  have hta : ∀ b < (rowT tn (n + 1) 0 S).length, t ^ b / (b.factorial : ℝ) * S
      ≤ (((rowT tn (n + 1) 0 S).getD b 0 : ℕ) : ℝ) := by
    intro b hb
    rw [hlen] at hb
    simpa using hrow b hb
  have := psiAux_dom z t zn hz hz0 ht0 (rowT tn (n + 1) 0 S) hta (rowT tn (n + 1) 0 S) 0 S (by simp)
    (by
      intro i hi
      rw [hlen] at hi
      exact hrow i hi) d
  rw [hlen, ← psi_eq_sum] at this
  exact this

lemma psi1DU_len (tn zn n : ℕ) : 2 * n + 1 ≤ (psi1DU n tn zn).length := by
  have hlen : (rowT tn (n + 1) 0 S).length = n + 1 := rowT_len tn _ _ _
  have := psiAux_len zn (rowT tn (n + 1) 0 S) (rowT tn (n + 1) 0 S) S (by
    intro h
    rw [h] at hlen
    simp at hlen)
  rw [hlen] at this
  show 2 * n + 1 ≤ (psiAux zn (rowT tn (n + 1) 0 S) (rowT tn (n + 1) 0 S) S).length
  omega

/-! ### Dominated lists, the Cauchy product and the powers -/

/-- The list has at least `N + 1` entries and dominates `f * S` up to degree `N`. -/
def DomL (N : ℕ) (L : List ℕ) (f : ℕ → ℝ) : Prop :=
  N + 1 ≤ L.length ∧ ∀ i ≤ N, 0 ≤ f i ∧ f i * S ≤ (((L.getD i 0 : ℕ)) : ℝ)

lemma dot_eq : ∀ (p X : List ℕ) (acc : ℕ),
    dot p X acc = acc + ∑ i ∈ range (min p.length X.length), p.getD i 0 * X.getD i 0 := by
  intro p
  induction p with
  | nil => intro X acc; cases X <;> simp [dot]
  | cons x xs ih =>
    intro X acc
    cases X with
    | nil => simp [dot]
    | cons y ys =>
      have hm : min (xs.length + 1) (ys.length + 1) = min xs.length ys.length + 1 := by omega
      have e : dot (x :: xs) (y :: ys) acc = dot xs ys (acc + x * y) := by
        first | rfl | simp [dot]
      rw [e, ih, List.length_cons, List.length_cons, hm, Finset.sum_range_succ']
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      ring

lemma mulAux_len (p : List ℕ) : ∀ (q qrev : List ℕ), (mulAux p q qrev).length = q.length := by
  intro q
  induction q with
  | nil => intro qrev; rfl
  | cons h tl ih => intro qrev; simp [mulAux, ih]

lemma mulAux_getD (p : List ℕ) : ∀ (q qrev : List ℕ) (j : ℕ), j < q.length →
    (mulAux p q qrev).getD j 0 = dot p ((q.take (j + 1)).reverse ++ qrev) 0 / S + 1 := by
  intro q
  induction q with
  | nil => intro qrev j hj; simp at hj
  | cons h tl ih =>
    intro qrev j hj
    cases j with
    | zero => simp [mulAux]
    | succ j =>
      have := ih (h :: qrev) j (by simpa using hj)
      simp only [mulAux, List.getD_cons_succ]
      rw [this]
      simp [List.take_succ_cons, List.reverse_cons, List.append_assoc]

lemma rev_take_getD (q : List ℕ) (j i : ℕ) (hj : j < q.length) (hi : i ≤ j) :
    ((q.take (j + 1)).reverse).getD i 0 = q.getD (j - i) 0 := by
  have hl : (q.take (j + 1)).length = j + 1 := by simp; omega
  have h1 := List.getElem?_reverse (l := q.take (j + 1)) (i := i) (by omega)
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, h1]
  have e : (q.take (j + 1)).length - 1 - i = j - i := by omega
  rw [e]
  have hlt : j - i < j + 1 := by omega
  first
    | simp [List.getElem?_take_of_lt hlt]
    | simp [List.getElem?_take, hlt]

lemma mulAux_dom (N : ℕ) (f g : ℕ → ℝ) (p q : List ℕ) (hp : DomL N p f) (hq : DomL N q g) :
    DomL N (mulAux p q []) (cmul f g) := by
  refine ⟨?_, ?_⟩
  · rw [mulAux_len]; exact hq.1
  · intro d hd
    have hdq : d < q.length := by have := hq.1; omega
    have hdp : d + 1 ≤ p.length := by have := hp.1; omega
    have hget := mulAux_getD p q [] d hdq
    rw [List.append_nil] at hget
    rw [hget]
    have hnn : 0 ≤ cmul f g d := sum_nonneg fun x hx => by
      have hx' := mem_antidiagonal.1 hx
      exact mul_nonneg (hp.2 x.1 (by omega)).1 (hq.2 x.2 (by omega)).1
    refine ⟨hnn, ?_⟩
    apply up_div _ _ S_nat_pos
    rw [le_div_iff₀ S_pos]
    have hXlen : ((q.take (d + 1)).reverse).length = d + 1 := by simp; omega
    rw [dot_eq, hXlen]
    have hmin : min p.length (d + 1) = d + 1 := by omega
    rw [hmin]
    have hc : cmul f g d = ∑ i ∈ range (d + 1), f i * g (d - i) := by
      unfold cmul
      exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk (fun x => f x.1 * g x.2) d
    rw [hc, Finset.sum_mul, Finset.sum_mul]
    simp only [zero_add]
    push_cast
    refine sum_le_sum fun i hi => ?_
    have hi' : i ≤ d := by have := mem_range.1 hi; omega
    rw [rev_take_getD q d i hdq hi']
    have h1 := hp.2 i (by omega)
    have h2 := hq.2 (d - i) (by omega)
    calc f i * g (d - i) * S * S = (f i * S) * (g (d - i) * S) := by ring
      _ ≤ _ := mul_le_mul h1.2 h2.2 (mul_nonneg h2.1 S_pos.le) (Nat.cast_nonneg _)

lemma cpow_add (z t : ℝ) (n a b N : ℕ) :
    cpow (psi z t n) (a + b) N = ∑ p ∈ antidiagonal N, cpow (psi z t n) a p.1 * cpow (psi z t n) b p.2 := by
  rw [cpow_eq, pow_add, Polynomial.coeff_mul]
  refine sum_congr rfl fun p _ => ?_
  rw [cpow_eq, cpow_eq]

lemma cpow_nonneg (z t : ℝ) (hz : 0 ≤ z) (ht : 0 ≤ t) (n : ℕ) : ∀ k d, 0 ≤ cpow (psi z t n) k d := by
  intro k
  induction k with
  | zero => intro d; unfold cpow; split_ifs <;> norm_num
  | succ k ih =>
    intro d
    simp only [cpow, cmul]
    exact sum_nonneg fun p _ => mul_nonneg (psi_nonneg z t hz ht n _) (ih _)

lemma pow1DU_dom (z t : ℝ) (n N : ℕ) : ∀ (b j : ℕ) (p : List ℕ),
    DomL N p (cpow (psi z t n) j) → DomL N (pow1DU b p) (cpow (psi z t n) (j * 2 ^ b)) := by
  intro b
  induction b with
  | zero => intro j p h; simpa [pow1DU] using h
  | succ b ih =>
    intro j p h
    have h2 := mulAux_dom N _ _ p p h h
    have e : cmul (cpow (psi z t n) j) (cpow (psi z t n) j) = cpow (psi z t n) (j + j) := by
      funext d
      unfold cmul
      rw [cpow_add]
    rw [e] at h2
    have := ih (j + j) _ h2
    have e2 : (j + j) * 2 ^ b = j * 2 ^ (b + 1) := by ring
    rw [e2] at this
    simpa [pow1DU] using this

/-! ### The soundness theorem -/

theorem check1D_sound (b n T tn zn e : ℕ) (h : check1D b n T tn zn e = true) :
    pT (Fin (2 ^ b)) n n (T + 1) ≤ 1023 / 2 ^ (e + 10) := by
  simp only [check1D, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨hmain, htn⟩, hzn⟩, hznD⟩ := h
  haveI : Nonempty (Fin (2 ^ b)) := ⟨⟨0, by positivity⟩⟩
  have hD : (0 : ℝ) < D := D_pos
  have hS : (0 : ℝ) < S := S_pos
  have hDne : (D : ℝ) ≠ 0 := hD.ne'
  have htn' : (1 : ℝ) ≤ tn := by exact_mod_cast htn
  have hzn' : (1 : ℝ) ≤ zn := by exact_mod_cast hzn
  have hznD' : (zn : ℝ) ≤ D := by exact_mod_cast hznD
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = (zn : ℝ) / D := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (tn : ℝ) / D := ⟨_, rfl⟩
  have hz0 : 0 < z := by rw [hz]; exact div_pos (by linarith) hD
  have hz1 : z ≤ 1 := by rw [hz, div_le_one hD]; exact hznD'
  have ht0 : 0 < t := by rw [ht]; exact div_pos (by linarith) hD
  have e1 : ∀ d, cpow (psi z t n) 1 d = psi z t n d := fun d => by rw [cpow_eq, pow_one, coeff_Psi]
  have hpsi : DomL (2 * n) (psi1DU n tn zn) (cpow (psi z t n) 1) := by
    refine ⟨psi1DU_len tn zn n, fun i _ => ?_⟩
    rw [e1]
    exact ⟨psi_nonneg z t hz0.le ht0.le n i, psi1DU_dom tn zn n z t hz ht hz0.le ht0.le i⟩
  have hpow := pow1DU_dom z t n (2 * n) b 1 _ hpsi
  have hP' := (hpow.2 (2 * n) le_rfl).2
  rw [one_mul] at hP'
  have key := total1D_le (R := Fin (2 ^ b)) z t hz0 hz1 ht0 n T
  rw [Fintype.card_fin] at key
  push_cast at key
  have hmain' : ((((pow1DU b (psi1DU n tn zn)).getD (2 * n) 0 : ℕ) : ℝ)) * (((n.factorial : ℝ)) * (n.factorial : ℝ))
        * (D : ℝ) ^ (2 * n + T) * 2 ^ (e + 10)
      ≤ 1023 * S * ((2 : ℝ) ^ b * tn) ^ (2 * n) * (zn : ℝ) ^ T := by
    exact_mod_cast hmain
  set P : ℝ := ((((pow1DU b (psi1DU n tn zn)).getD (2 * n) 0 : ℕ) : ℝ)) with hPdef
  set Q : ℝ := cpow (psi z t n) (2 ^ b) (2 * n) with hQdef
  have hW0 : 0 < z ^ T * ((2 : ℝ) ^ b * t) ^ (2 * n) := by positivity
  have hW : z ^ T * ((2 : ℝ) ^ b * t) ^ (2 * n) = (zn : ℝ) ^ T * ((2 : ℝ) ^ b * tn) ^ (2 * n) / (D : ℝ) ^ (2 * n + T) := by
    have h1 : z ^ T = (zn : ℝ) ^ T / (D : ℝ) ^ T := by rw [hz, div_pow]
    have h2 : ((2 : ℝ) ^ b * t) ^ (2 * n) = ((2 : ℝ) ^ b * tn) ^ (2 * n) / (D : ℝ) ^ (2 * n) := by
      rw [ht, ← mul_div_assoc, div_pow]
    rw [h1, h2, pow_add]
    field_simp
    try ring
  have hQ : (n.factorial : ℝ) ^ 2 * Q ≤ (n.factorial : ℝ) ^ 2 * P / S := by
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [le_div_iff₀ hS]
    exact hP'
  have hfin : (n.factorial : ℝ) ^ 2 * P / S ≤ 1023 / 2 ^ (e + 10) * (z ^ T * ((2 : ℝ) ^ b * t) ^ (2 * n)) := by
    rw [hW, div_le_iff₀ hS]
    have e3 : 1023 / (2 : ℝ) ^ (e + 10) * ((zn : ℝ) ^ T * ((2 : ℝ) ^ b * tn) ^ (2 * n) / (D : ℝ) ^ (2 * n + T)) * S
        = 1023 * S * ((2 : ℝ) ^ b * tn) ^ (2 * n) * (zn : ℝ) ^ T / ((2 : ℝ) ^ (e + 10) * (D : ℝ) ^ (2 * n + T)) := by
      field_simp
      try ring
    rw [e3, le_div_iff₀ (by positivity)]
    calc (n.factorial : ℝ) ^ 2 * P * ((2 : ℝ) ^ (e + 10) * (D : ℝ) ^ (2 * n + T))
        = P * ((n.factorial : ℝ) * (n.factorial : ℝ)) * (D : ℝ) ^ (2 * n + T) * 2 ^ (e + 10) := by ring
      _ ≤ _ := hmain'
  have hmul : pT (Fin (2 ^ b)) n n (T + 1) * (z ^ T * ((2 : ℝ) ^ b * t) ^ (2 * n))
      ≤ 1023 / 2 ^ (e + 10) * (z ^ T * ((2 : ℝ) ^ b * t) ^ (2 * n)) := by
    calc pT (Fin (2 ^ b)) n n (T + 1) * (z ^ T * ((2 : ℝ) ^ b * t) ^ (2 * n))
        = pT (Fin (2 ^ b)) n n (T + 1) * z ^ T * ((2 : ℝ) ^ b * t) ^ (2 * n) := by ring
      _ ≤ (n.factorial : ℝ) ^ 2 * Q := key
      _ ≤ _ := hQ
      _ ≤ _ := hfin
  exact le_of_mul_le_mul_right hmul hW0

#print axioms rowT_dom
#print axioms rowB_wab
#print axioms psiAux_dom
#print axioms psi1DU_dom
#print axioms mulAux_dom
#print axioms pow1DU_dom
#print axioms check1D_sound

end ShrincsGolfCandidate.Match.Num
