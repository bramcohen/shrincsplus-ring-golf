import LateDirectBankVerified
import LateDirectHigh
import LateDirectLevelProof
import LateDirectSpanBook
import LateDirectTermTables
import LateDirectDirectory

/-! # Compact zero-table `LateDirect` backward recurrence for `n ∈ {3, 4, 5, 6}` (C2 core)

Extends the `LateDirect` soundness tower (`Sat.result_le_shared`, `Numeric.Lookup.step_ok`,
`Numeric.Diagonal.{price_bound, pooled_bound, kept_bound}`, `Ordered.Census.satDirect`) to
low loads `n ≤ 6` via a nested-simplex `Array`-memoized page `memoize n P`, avoiding all 21
excluded `ChainPrefixProof` deck/trace modules and ~180 public `ChainPrefixProof*` files.
-/

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows.Low
open Finset
open Reentry.Paired.Forest.Single.Prefix
open Mixed Mixed.Kernel Sat Sat.Numeric Sat.Numeric.Lookup Sat.Numeric.Diagonal
open _root_.Uniform2754.LateProduct.Fast

set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
set_option exponentiation.threshold 2000000

/-- Computable `Nat`-only invoice page dominating `directPrices.invoices n b` for `n ≤ 28, b ≤ 10`. -/
def spanInvPage (n b : ℕ) : Page :=
  if 8 ≤ b then
    let T := Bank.Run.Span.prices Bank.Run.Span.terminalLevels.read n b
    let pool4 := fun i k r => Bank.Run.Ends.sum4 (T.other Bank.Run.Shared.rates.pool b n i k r)
    ⟨fun i age w =>
      let base := pool4 i w.k (w.x + w.y + w.z)
      if Numeric.eligible age w then
        min base (Bank.Run.Ends.sum4 (T.kept Bank.Run.Shared.rates b n i (Twin.pack w)))
      else base,
     fun i k => pool4 i k (n - k)⟩
  else zero

theorem spanInvPage_above {n b : ℕ} (hn : n ≤ 28) (hb : b ≤ 10) :
    PageBelow n (directPrices.invoices n b) (spanInvPage n b) := by
  by_cases h8 : 8 ≤ b
  · have hp := price_bound Ending.Invoice.Scale.checked hn h8 hb
    have hv : TermValid Bank.Run.Shared.rates.fine Bank.Run.Shared.rates.pool := terminal_valid
    simp only [Numeric.Prices.invoices, Numeric.book, spanInvPage, if_pos h8]
    constructor
    · intro i age w hw
      have hpool : four (fun c => (directPrices.make sheet n b c).other i w.k (w.x + w.y + w.z)) ≤
          Bank.Run.Ends.sum4 ((Bank.Run.Span.prices Bank.Run.Span.terminalLevels.read n b).other
            Bank.Run.Shared.rates.pool b n i w.k (w.x + w.y + w.z)) :=
        four_le (fun c => pooled_bound hp hv hn h8 hb c i w.k (w.x + w.y + w.z) hw)
      by_cases hel : Numeric.eligible age w = true
      · simp only [hel, if_true]
        have hage : age = 3 := by
          unfold Numeric.eligible at hel
          exact (of_decide_eq_true hel).1
        subst hage
        have hkept : four (fun c => (directPrices.make sheet n b c).kept i w) ≤
            Bank.Run.Ends.sum4 ((Bank.Run.Span.prices Bank.Run.Span.terminalLevels.read n b).kept
              Bank.Run.Shared.rates b n i (Twin.pack w)) :=
          four_le (fun c => kept_bound hp hv hn h8 hb c i w hw hel)
        exact min_le_min hpool hkept
      · simp only [hel, if_false]
        exact hpool
    · intro i k hk
      exact four_le (fun c => pooled_bound hp hv hn h8 hb c i k (n - k) (by omega))
  · simp only [Numeric.Prices.invoices, Numeric.book, spanInvPage, if_neg h8]
    exact ⟨fun _ _ _ _ => le_rfl, fun _ _ _ => le_rfl⟩

theorem advance_mono_invoice {u b n : ℕ} (A : Deck) {I₁ I₂ : Page} (Q : Page)
    (hI : PageBelow n I₁ I₂) :
    PageBelow n (advance u b n A I₁ Q) (advance u b n A I₂ Q) := by
  have mono : ∀ x y c : ℕ, x ≤ y → roundUp n (x + c + 12) ≤ roundUp n (y + c + 12) := by
    intro x y c hxy
    unfold roundUp Packed.upward
    apply Nat.mul_le_mul_left
    apply Nat.div_le_div_right
    omega
  exact ⟨fun i age w hw => mono _ _ _ (hI.fine i age w hw),
         fun i k hk => mono _ _ _ (hI.pool i k hk)⟩

private theorem pageBelow_trans {n : ℕ} {P Q R : Page}
    (h1 : PageBelow n P Q) (h2 : PageBelow n Q R) : PageBelow n P R :=
  ⟨fun i age w hw => (h1.fine i age w hw).trans (h2.fine i age w hw),
   fun i k hk => (h1.pool i k hk).trans (h2.pool i k hk)⟩

/-- Exact nested-simplex `Array` memoization of `P : Page` on `1 ≤ age ≤ 3`, `k+x+y+z ≤ n`,
and `{0, 2}` tags, falling back to `P` outside the cacheable domain. -/
def memoize (n : ℕ) (P : Page) : Page :=
  let fineArr := Array.ofFn fun (ib : Fin 2) =>
    let i := ib.val == 1
    Array.ofFn fun (a0 : Fin 3) =>
      let age := a0.val + 1
      Array.ofFn fun (k : Fin (n + 1)) =>
        Array.ofFn fun (x : Fin (n + 1 - k.val)) =>
          Array.ofFn fun (y : Fin (n + 1 - k.val - x.val)) =>
            Array.ofFn fun (z : Fin (n + 1 - k.val - x.val - y.val)) =>
              Array.ofFn fun (tb : Fin 8) =>
                let tx := if tb.val / 4 == 1 then 2 else 0
                let ty := if (tb.val / 2) % 2 == 1 then 2 else 0
                let tz := if tb.val % 2 == 1 then 2 else 0
                P.fine i age ⟨k.val, x.val, y.val, z.val, tx, ty, tz⟩
  let poolArr := Array.ofFn fun (ib : Fin 2) =>
    let i := ib.val == 1
    Array.ofFn fun (k : Fin (n + 1)) => P.pool i k.val
  { fine := fun i age w =>
      if h : 1 ≤ age ∧ age ≤ 3 ∧ w.k + w.x + w.y + w.z ≤ n ∧
          (w.tx = 0 ∨ w.tx = 2) ∧ (w.ty = 0 ∨ w.ty = 2) ∧ (w.tz = 0 ∨ w.tz = 2) then
        let ib := if i then 1 else 0
        let tb := (if w.tx = 2 then 4 else 0) + (if w.ty = 2 then 2 else 0) + (if w.tz = 2 then 1 else 0)
        ((((((fineArr[ib]'(by simp [fineArr]; split <;> omega))
          [age - 1]'(by simp [fineArr]; omega))
          [w.k]'(by simp [fineArr]; omega))
          [w.x]'(by simp [fineArr]; omega))
          [w.y]'(by simp [fineArr]; omega))
          [w.z]'(by simp [fineArr]; omega))
          [tb]'(by simp [fineArr]; split <;> split <;> split <;> omega)
      else P.fine i age w
    pool := fun i k =>
      if hk : k ≤ n then
        (poolArr[if i then 1 else 0]'(by simp [poolArr]; split <;> omega))
          [k]'(by simp [poolArr]; omega)
      else P.pool i k }

theorem memoize_above (n : ℕ) (P : Page) : PageBelow n P (memoize n P) := by
  constructor
  · intro i age w _
    unfold memoize
    dsimp only
    split_ifs with h
    · obtain ⟨ha1, ha3, hsum, htx, hty, htz⟩ := h
      simp only [Array.getElem_ofFn]
      have hage : age - 1 + 1 = age := by omega
      have hib : ((if i then 1 else 0) == 1) = i := by cases i <;> rfl
      have htb :
          (if ((if w.tx = 2 then 4 else 0) + (if w.ty = 2 then 2 else 0) + (if w.tz = 2 then 1 else 0)) / 4 == 1 then 2 else 0) = w.tx ∧
          (if (((if w.tx = 2 then 4 else 0) + (if w.ty = 2 then 2 else 0) + (if w.tz = 2 then 1 else 0)) / 2) % 2 == 1 then 2 else 0) = w.ty ∧
          (if ((if w.tx = 2 then 4 else 0) + (if w.ty = 2 then 2 else 0) + (if w.tz = 2 then 1 else 0)) % 2 == 1 then 2 else 0) = w.tz := by
        rcases htx with hx | hx <;> rcases hty with hy | hy <;> rcases htz with hz | hz <;>
          simp [hx, hy, hz]
      rw [hage, hib, htb.1, htb.2.1, htb.2.2]
      exact le_rfl
    · exact le_rfl
  · intro i k hk
    unfold memoize
    dsimp only
    rw [dif_pos hk]
    simp only [Array.getElem_ofFn]
    have hib : ((if i then 1 else 0) == 1) = i := by cases i <;> rfl
    rw [hib]
    exact le_rfl

/-- Memoized width-16 suffix pages for `d = 0..9` (`b = 10, 9, ..., 2`), computed once per `n`. -/
def suffixPage (n : ℕ) : ℕ → Page
  | 0 => zero
  | d + 1 =>
    let b := 10 - d
    memoize n (step tables 16 b n (spanInvPage n b) (suffixPage n d))

/-- Full memoized page schedule `X b` (`b = 0..11`) sharing `suffixPage n` on `b = 2..10`. -/
def memoSchedule (u n : ℕ) (b : ℕ) : Page :=
  if 2 ≤ b then suffixPage n (11 - b)
  else if b = 1 then memoize n (step tables u 1 n (spanInvPage n 1) (suffixPage n 9))
  else memoize n (step tables u 0 n (spanInvPage n 0)
    (memoize n (step tables u 1 n (spanInvPage n 1) (suffixPage n 9))))

theorem memoSchedule_ok {u n : ℕ} (hu : Width u) (hn : n ≤ 28) :
    SharedUpper u n (sharedDeck Direct.deck u) (directPrices.invoices n) (memoSchedule u n) := by
  intro b hb
  have hw : Width (sharedWidth u b) := by
    unfold sharedWidth
    split
    · exact Or.inl rfl
    · exact hu
  have hstep : PageBelow n
      (advance (sharedWidth u b) b n (sharedDeck Direct.deck u b)
        (directPrices.invoices n b) (memoSchedule u n (b + 1)))
      (memoize n (step tables (sharedWidth u b) b n (spanInvPage n b) (memoSchedule u n (b + 1)))) := by
    refine pageBelow_trans
      (advance_mono_invoice (sharedDeck Direct.deck u b) (memoSchedule u n (b + 1))
        (spanInvPage_above hn hb)) ?_
    refine pageBelow_trans ?_ (memoize_above n _)
    exact step_ok tables_ok hw hn (spanInvPage n b) (memoSchedule u n (b + 1))
  have hsched :
      memoize n (step tables (sharedWidth u b) b n (spanInvPage n b) (memoSchedule u n (b + 1))) =
      memoSchedule u n b := by
    by_cases h2 : 2 ≤ b
    · have h2' : 2 ≤ b + 1 := by omega
      have hsw : sharedWidth u b = 16 := by simp [sharedWidth, h2]
      have h11 : 11 - b = (11 - (b + 1)) + 1 := by omega
      have h10 : 10 - (11 - (b + 1)) = b := by omega
      simp only [memoSchedule, if_pos h2, if_pos h2', hsw, h11, suffixPage, h10]
    · by_cases h1 : b = 1
      · subst h1
        simp only [memoSchedule, sharedWidth]
        rfl
      · have h0 : b = 0 := by omega
        subst h0
        simp only [memoSchedule, sharedWidth]
        rfl
  rw [hsched] at hstep
  exact hstep

/-- Computable backward-recurrence numerator for `(u, n)` sharing `suffixPage n 9`. -/
def lowNum (u n : ℕ) : ℕ :=
  let P0 := memoSchedule u n 0
  total (fun k => n.choose k * (u - 1) ^ (n - k) * P0.fine false 3 (origin k)) (n + 1)

/-- Main low-load direct bound: works for any `i : Fin 28` (`n = i.val + 1 ≤ 28`, no `7 ≤ n` needed). -/
theorem lowDirect_le (k : Fin 3) (i : Fin 28) (N : ℕ)
    (hN : lowNum (Event.width k) (i.val + 1) ≤ N) :
    acrossDates direct k i ≤ directFee k i N := by
  have ag : ∀ b, b ≤ 10 → Agrees (sharedDeck Direct.deck (Event.width k) b) 28
      (sharedWidth (Event.width k) b) b := fun b _ => Direct.agrees _ b
  have hu := widthOK k
  have hn : i.val + 1 ≤ 28 := i.isLt
  have hres : result (Event.width k) (i.val + 1) (sharedDeck Direct.deck (Event.width k))
      (directPrices.invoices (i.val + 1)) ≤ N := by
    refine (result_le_shared hu hn ag (memoSchedule_ok hu hn)).trans ?_
    unfold lowNum at hN
    rw [total_eq] at hN
    exact hN
  have inv := directPrices.invoices_ok (Event.width k) (i.val + 1)
  rw [canonical_eq] at inv
  exact Ordered.Census.satDirect k i _ _ (shared_agrees ag) inv N hres

#print axioms spanInvPage_above
#print axioms memoize_above
#print axioms memoSchedule_ok
#print axioms lowDirect_le
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Rows.Low
