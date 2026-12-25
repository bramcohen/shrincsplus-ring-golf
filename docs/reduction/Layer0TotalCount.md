# 1D Total-Ball Fixed-Point Node Checker (`check1D` Specification)

**Status.** A math worker's specification of a replacement checker for the one layer-0 node whose certified bound is too weak for the candidate (the 16-owner join at 7 bits, 422 and 1,096). The inequality chain of section 2 has been read once by the lead and looks right (the expansion is the exact occupancy count of both lists, and the relaxation only enlarges a sum of nonnegative terms); it has not had an independent read. The witness value is the author's own computation with its own script, not repeated by anyone else. The real-valued inequality of section 2 (steps 1 to 3) has since been proved in Lean as `total1D_le` in [Uniform2752Total1DMath.lean](../../src/Uniform2752Total1DMath.lean). The checker and `check1D_sound` have since been proved as well, with the definitions exactly as in section 4 ([Uniform2752Total1DCheck.lean](../../src/Uniform2752Total1DCheck.lean)). What remains is the witness evaluation of section 5. The sentence that follows describes the state when this page was written: `check1D` and `check1D_sound` are proposed definitions and a proposed statement, and whether the kernel can evaluate the witness in acceptable time is not known.

## 1. What Is Bounded and Drop-In Target

In `src/Alias29PortNode.lean:28`, for alphabet $R = \mathrm{Fin}(2^b)$, list lengths $(n, n)$, and pair threshold $T + 1$,
$$p_T(\mathrm{Fin}(2^b), n, n, T + 1) \;:=\; \Pr_{(f, g) \leftarrow R^n \times R^n}\!\bigl[\#\{(i, j) \in \mathrm{Fin}\, n \times \mathrm{Fin}\, n : f(i) = g(j)\} < T + 1\bigr].$$
The existing checker `ShrincsGolfCandidate.Match.Num.check` (`src/Alias29PortNumbers.lean:29-34`, `check_sound` at `src/Alias29PortNum.lean:169-170`) bounds $p_T$ via independent Poissonization of the two lists, losing two 1D central-term factors $(\mathbb{P}[\mathrm{Pois}(\lambda) = n])^2 \approx (2\pi n)^{-1} \approx 2^{-11.37}$ versus the single 1D total-ball central term $\mathbb{P}[\mathrm{Pois}(2\lambda) = 2n] \approx (4\pi n)^{-1/2} \approx 2^{-6.18}$ (plus binomial $2n$-split tilt), so at $(b, n, T) = (7, 422, 1095)$ (`node4_0` in `src/Alias29Shortage.lean:195-196`) `Num.check` cannot certify any $e \ge 33$.

The replacement checker `check1D` keeps 1D polynomial squaring (degree $2n$, no 2D polynomial) by tracking only the **combined** ball count $d_r = a_r + b_r$ across residues $r \in R$, proving the identical conclusion
$$p_T(\mathrm{Fin}(2^b), n, n, T + 1) \;\le\; \frac{1023}{2^{e + 10}}$$
so `Alias29.Shortage.jt_small` (`src/Alias29Shortage.lean:50`) accepts `check1D_sound` as a one-line drop-in.

---

## 2. Mathematical Inequality Chain

Fix $b, n, T \in \mathbb{N}$, $R := \mathrm{Fin}(2^b)$ ($|R| = 2^b \ge 1$), and reals $0 < z \le 1$ and $t > 0$.

1. **Markov on pair count** (`src/Alias29PortNode.lean:35-43`): since $0 < z \le 1$, $\mathbf{1}[\mathrm{cnt}(f, g) < T + 1] \cdot z^T \le z^{\mathrm{cnt}(f, g)} = \mathrm{wt}(z, f, g)$, hence
   $$p_T(R, n, n, T + 1) \cdot z^T \;\le\; \frac{\mathrm{Zs}(R, z, n, n)}{|R|^{2n}}, \qquad \mathrm{Zs}(R, z, n, n) := \sum_{g : \mathrm{Fin}\, n \to R} \sum_{f : \mathrm{Fin}\, n \to R} \mathrm{wt}(z, f, g).$$

2. **Exact occupancy expansion of $\mathrm{Zs}(R, z, n, n)$** (homogeneous degree-$n$ specialization of `src/Alias29PortChernoff.lean:67-120`): for any $y : R \to \mathbb{R}$, iterating the binomial identity $(x + w)^k / k! = \sum_{i + j = k} (x^i / i!)(w^j / j!)$ (`ex_add_le`, `src/Alias29PortChernoff.lean:24-36`) over `Finset.univ : Finset R` yields the exact identity
   $$\frac{\bigl(\sum_{r \in R} y_r\bigr)^n}{n!} \;=\; \sum_{\substack{a \in (0..n)^R \\ \sum_{r \in R} a_r = n}} \prod_{r \in R} \frac{y_r^{a_r}}{a_r!}$$
   (every tuple with $\sum_r a_r = n$ automatically satisfies $a_r \le n$ for all $r$). Applying this identity first to `Zs_eq` (`\sum_g (\sum_r t \prod_j \text{if } r = g(j) \text{ then } z \text{ else } 1)^n / n!`), swapping $\sum_g$ inside $\sum_a$ via $\sum_{g : \mathrm{Fin}\, n \to R} \prod_{r \in R} (\prod_j \dots)^{a_r} = (\sum_{r \in R} z^{a_r})^n$ (`src/Alias29PortChernoff.lean:97-118`), and applying the same identity a second time to $(\sum_{r \in R} t z^{a_r})^n / n!$ gives the **exact equality**
   $$\frac{t^{2n}}{(n!)^2} \cdot \mathrm{Zs}(R, z, n, n) \;=\; \sum_{\substack{a \in (0..n)^R \\ \sum_r a_r = n}} \sum_{\substack{b \in (0..n)^R \\ \sum_r b_r = n}} \prod_{r \in R} \left(\frac{t^{a_r}}{a_r!} \cdot \frac{t^{b_r}}{b_r!} \cdot z^{a_r b_r}\right).$$

3. **Diagonal-to-1D total-ball relaxation**: every summand on the right is $\ge 0$ (since $t > 0, z > 0$), and the index predicate $(\sum_r a_r = n \land \sum_r b_r = n)$ implies $\sum_r (a_r + b_r) = 2n$. By `Finset.sum_le_sum_of_subset_of_nonneg`,
   $$\frac{t^{2n}}{(n!)^2} \cdot \mathrm{Zs}(R, z, n, n) \;\le\; \sum_{\substack{(a, b) \in ((0..n) \times (0..n))^R \\ \sum_r (a_r + b_r) = 2n}} \prod_{r \in R} \left(\frac{t^{a_r}}{a_r!} \cdot \frac{t^{b_r}}{b_r!} \cdot z^{a_r b_r}\right) \;=\; \bigl(\psi_{t, z, n}^{\ast |R|}\bigr)(2n),$$
   where the single-residue 1D kernel $\psi_{t, z, n} : \mathbb{N} \to \mathbb{R}$ and truncated 1D Cauchy product $(F \ast G) : \mathbb{N} \to \mathbb{R}$ are
   $$\psi_{t, z, n}(d) \;:=\; \sum_{\substack{0 \le a, b \le n \\ a + b = d}} \frac{t^a}{a!} \cdot \frac{t^b}{b!} \cdot z^{ab}, \qquad (F \ast G)(d) \;:=\; \sum_{i = 0}^d F(i)\, G(d - i),$$
   and $\psi^{\ast 2^b}$ is computed on degrees $0 \dots 2n$ by $b$ repeated squarings $F \mapsto F \ast F$ (since $(F \ast G)(2n)$ depends only on indices $\le 2n$).

4. **Fixed-point clearing**: put $D := 4096$, $t := tn / D$, $z := zn / D$. Given any $P \in \mathbb{N}$ satisfying $\bigl(\psi_{t, z, n}^{\ast 2^b}\bigr)(2n) \cdot S \le P$, chaining (1)–(3) gives
   $$p_T(\mathrm{Fin}(2^b), n, n, T + 1) \;\le\; \frac{\mathrm{Zs}(R, z, n, n)}{2^{2bn} z^T} \;\le\; \frac{(n!)^2 \, \bigl(\psi_{t, z, n}^{\ast 2^b}\bigr)(2n)}{(2^b t)^{2n} z^T} \;\le\; \frac{P \cdot (n!)^2 \cdot D^{2n + T}}{S \cdot (2^b \cdot tn)^{2n} \cdot zn^T}.$$

---

## 3. Parameters $(zn, tn, S)$ and Required Side Conditions

Reusing `S := 2 ^ 160` and `D := 4096` from `src/Alias29PortNumbers.lean:4-6`:

| Parameter | Meaning | Soundness precondition | Role in fixed-point evaluation |
| :--- | :--- | :--- | :--- |
| `S = 2 ^ 160` | Fixed-point scale | `0 < S` (constant) | Every rounded division uses `x / d + 1` (`Alias29PortNum.le_div_succ`), adding at most $1/S = 2^{-160}$ per step. |
| `zn : ℕ` | Pair fugacity $z = zn / D$ | `1 ≤ zn` and `zn ≤ D` | Ensures $0 < z \le 1$ (needed in step 1 Markov inequality and $zn^T > 0$ when clearing denominators). |
| `tn : ℕ` | Ball pre-scale $t = tn / D$ | `1 ≤ tn` | Ensures $t > 0$ and $(2^b \cdot tn)^{2n} > 0$. Algebraically $t^{2n}$ cancels in step 4, so **any** $tn \ge 1$ is sound; numerically, choosing $t \approx 5.13$ (`tn = 20994`) makes $(n!)^2 / (2^b t)^{2n} \approx 2^{-1746}$, shrinking the $+1/S$ rounding increments to $< 2^{-1890}$ (whereas $t \le 1$ would amplify $1/S$ by $(422!)^2 / 128^{844} \approx 2^{244}$). |

No truncation parameter `f` (or `2 * mn ≤ (f + 1) * D` guard) is needed: the sum $0 \le a, b \le n$ in $\psi_{t, z, n}$ is already finite.

---

## 4. Computable Lean Definitions and Soundness Theorem Statement

All list operations below use pure structural recursion (zero random indexing), executing $7 \times \binom{846}{2} = 2{,}502{,}045$ big-integer multiply-adds for `node4_0` under `by decide +kernel`.

```lean
namespace ShrincsGolfCandidate.Match.Num

/-- `rowT tn (n + 1) 0 S` produces `[t_0, ..., t_n]` with `(tn / D)^a / a! * S ≤ t_a`. -/
def rowT (tn : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | k + 1, a, cur => cur :: rowT tn k (a + 1) (cur * tn / (D * (a + 1)) + 1)

/-- For fixed `a` (`taa ≥ t^a / a! * S`, `za ≥ z^a * S`), `[c_0, ..., c_n]` with
    `(t^a / a!) * (t^b / b!) * z^(a * b) * S ≤ c_b`. -/
def rowB (taa za : ℕ) : List ℕ → ℕ → List ℕ
  | [], _ => []
  | tb :: tbs, zab =>
      ((taa * tb / S + 1) * zab / S + 1) :: rowB taa za tbs (zab * za / S + 1)

def addList : List ℕ → List ℕ → List ℕ
  | x :: xs, y :: ys => (x + y) :: addList xs ys
  | xs, [] => xs
  | [], ys => ys

/-- Horner assembly `∑_{a=0}^n u^a R_a(u)` of length `2 * n + 1`. -/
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

/-- Truncated Cauchy product of `p` and `q` to `q.length` terms, rounded up at scale `S`. -/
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

theorem check1D_sound (b n T tn zn e : ℕ) (h : check1D b n T tn zn e = true) :
    pT (Fin (2 ^ b)) n n (T + 1) ≤ 1023 / 2 ^ (e + 10)
```

---

## 5. Verified Witness for `node4_0` and `err4` (`src/Alias29Shortage.lean:195-212`)

At $(b, n, T) = (7, 422, 1095)$ with witness $(tn, zn) = (20994, 3432)$ ($t = 20994 / 4096 \approx 5.125488$, $z = 3432 / 4096 = 0.837890625$):
- `P = (pow1DU 7 (psi1DU 422 20994 3432)).getD 844 0` is a $1{,}589$-bit integer;
- $-\log_2\!\bigl(P \cdot (422!)^2 \cdot 4096^{1939} / (2^{160} \cdot (128 \cdot 20994)^{844} \cdot 3432^{1095})\bigr) = 35.973104$;
- `check1D 7 422 1095 20994 3432 35 = true` (passes $e = 34$ and $e = 35$; $e = 36$ is `false`).

Replacing `node4_0` in `src/Alias29Shortage.lean:195-196` by
```lean
theorem node4_0 : jt (1 / 2 ^ 126) 7 422 1096 ≤ 1 / 2 ^ 35 :=
  jt_small 7 422 1096 35 (by decide) (by decide)
    (ShrincsGolfCandidate.Match.Num.check1D_sound 7 422 1095 20994 3432 35 (by decide +kernel))
```
lowers the `node4_0` weight in `err4` (`src/Alias29Shortage.lean:208`, scale $2^{200}$) from $2^{168}$ to $2^{165} = 46768052394588893382517914646921056628989841375232$ and the `err4` total witness from $135 \cdot 2^{164}$ to $23 \cdot 2^{164} = 537832602537772273898956018439592151233383175815168$, certifying
$$\mathrm{errF}(2^{-126}, \mathrm{tr}\, 4) \;\le\; 8 \cdot 2^{-35} + 7 \cdot 2^{-36} \;=\; \frac{23}{2^{36}} \;\le\; \frac{39}{2^{36}}.$$

**Later status.** The witness of section 5 has been evaluated in Lean's kernel through a packed form of the checker ([Uniform2752Total1DPacked.lean](../../src/Uniform2752Total1DPacked.lean), each polynomial as one integer, exact squarings, an overflow test) and the node and tree bounds rebuilt from it ([Uniform2752Total1DWitness.lean](../../src/Uniform2752Total1DWitness.lean)). The list form of section 4 is proved sound but is not the one evaluated: the kernel's memory for it grows quadratically and would exceed 24 GiB.
