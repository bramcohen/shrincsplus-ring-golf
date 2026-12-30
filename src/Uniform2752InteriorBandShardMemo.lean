import Uniform2752InteriorBandRates
import Uniform2752InteriorBandCore

/-!
Association-list memoization combinators, complete-argument-keyed caches for
`Price.price`, `Rates.rates`, `Core.core`, `Core.tail`, and `Matrix.matrix` /
`Matrix.toBlock` / `Matrix.value`, checked `Price.root` bracket acceleration,
and the option-preserving inductive shard accumulator `shardSumAux` for
`InteriorJointClosure2752.md` §§4.1 and 4.3.

All caches key on the full argument tuple (including all constants fields) so
every cache hit returns the exact reference value (`Memo.Valid`), and every
failed band evaluation (`none`) propagates `none` through `shardSumAux` rather
than being silently charged as `0` by `Option.getD`.
-/

set_option autoImplicit false

namespace Uniform2752InteriorBandShardMemo

open Uniform2752InteriorBandPrice (Fee Column Tariff bitLength rootAux root price)
open Uniform2752InteriorBandRates (zero10 vmax zmax site complete per State finish Rates)
open Uniform2752InteriorBandValue (Vec Entry Op BlockIn)
open Uniform2752InteriorBandMatrix (Slot CoreRow TailRow MatIn FlagSrc BlockSrc matrix toBlock)
open Uniform2752InteriorBandCore (MaskTab CoreIn TailIn core tail)

/-! ### 1. Generic association-list memoization combinators (§4.1) -/

abbrev Memo (α β : Type) := List (α × β)

def Memo.Valid {α β : Type} (f : α → β) (m : Memo α β) : Prop :=
  ∀ k v, (k, v) ∈ m → v = f k

theorem Memo.valid_nil {α β : Type} (f : α → β) : Memo.Valid f [] := by
  intro _ _ h; cases h

theorem Memo.mem_of_lookup {α β : Type} [BEq α] [LawfulBEq α] {k : α} {v : β} :
    ∀ {m : Memo α β}, m.lookup k = some v → (k, v) ∈ m
  | [], h => nomatch h
  | (k', v') :: xs, h => by
      simp only [List.lookup] at h
      cases hbeq : (k == k')
      · rw [hbeq] at h
        exact List.mem_cons_of_mem _ (Memo.mem_of_lookup h)
      · rw [hbeq, Option.some.injEq] at h
        subst h
        have hk : k = k' := eq_of_beq hbeq
        subst hk
        exact List.mem_cons_self ..

def Memo.get {α β : Type} [BEq α] [LawfulBEq α] (f : α → β)
    (m : Memo α β) (k : α) : β × Memo α β :=
  match m.lookup k with
  | some v => (v, m)
  | none   =>
      let v := f k
      (v, (k, v) :: m)

theorem Memo.get_spec {α β : Type} [BEq α] [LawfulBEq α] (f : α → β)
    {m : Memo α β} (hm : Memo.Valid f m) (k : α) :
    (Memo.get f m k).1 = f k ∧ Memo.Valid f (Memo.get f m k).2 := by
  unfold Memo.get
  cases h : m.lookup k with
  | some v =>
      exact ⟨hm k v (Memo.mem_of_lookup h), hm⟩
  | none =>
      refine ⟨rfl, fun k' v' hmem => ?_⟩
      rcases List.mem_cons.mp hmem with ⟨rfl, rfl⟩ | htl
      · rfl
      · exact hm k' v' htl

def Memo.map {α γ σ : Type} (step : α → σ → γ × σ) : List α → σ → List γ × σ
  | [], s      => ([], s)
  | a :: as, s =>
      let r1 := step a s
      let r2 := Memo.map step as r1.2
      (r1.1 :: r2.1, r2.2)

theorem Memo.map_spec {α γ σ : Type} (Inv : σ → Prop) (spec : α → γ)
    (step : α → σ → γ × σ)
    (hstep : ∀ a s, Inv s → (step a s).1 = spec a ∧ Inv (step a s).2) :
    ∀ (xs : List α) (s : σ), Inv s →
      (Memo.map step xs s).1 = xs.map spec ∧ Inv (Memo.map step xs s).2
  | [], s, hs => ⟨rfl, hs⟩
  | a :: as, s, hs => by
      obtain ⟨h1, hs1⟩ := hstep a s hs
      obtain ⟨h2, hs2⟩ := Memo.map_spec Inv spec step hstep as (step a s).2 hs1
      exact ⟨by simp [Memo.map, h1, h2], hs2⟩

def Memo.foldl {α β σ : Type} (step : β → α → σ → β × σ) : List α → β → σ → β × σ
  | [], b, s      => (b, s)
  | a :: as, b, s =>
      let r1 := step b a s
      Memo.foldl step as r1.1 r1.2

theorem Memo.foldl_spec {α β σ : Type} (Inv : σ → Prop) (spec : β → α → β)
    (step : β → α → σ → β × σ)
    (hstep : ∀ b a s, Inv s → (step b a s).1 = spec b a ∧ Inv (step b a s).2) :
    ∀ (xs : List α) (b : β) (s : σ), Inv s →
      (Memo.foldl step xs b s).1 = xs.foldl spec b ∧ Inv (Memo.foldl step xs b s).2
  | [], b, s, hs => ⟨rfl, hs⟩
  | a :: as, b, s, hs => by
      obtain ⟨h1, hs1⟩ := hstep b a s hs
      obtain ⟨h2, hs2⟩ := Memo.foldl_spec Inv spec step hstep as (step b a s).1 (step b a s).2 hs1
      simpa [Memo.foldl, List.foldl, h1] using And.intro h2 hs2

/-! ### 2. Checked bracket acceleration for `Price.root` (§4.1) -/

private theorem pow_mono {a b : Nat} (hab : a ≤ b) : ∀ k : Nat, a ^ k ≤ b ^ k
  | 0 => Nat.le_refl 1
  | k + 1 => Nat.mul_le_mul (pow_mono hab k) hab

private theorem two_pow_pos : ∀ m : Nat, 0 < 2 ^ m
  | 0 => Nat.zero_lt_one
  | m + 1 => by
      rw [Nat.pow_succ]
      have ih := two_pow_pos m
      omega

private theorem two_pow_mono : ∀ {a b : Nat}, a ≤ b → 2 ^ a ≤ 2 ^ b
  | 0, _, _ => two_pow_pos _
  | a + 1, 0, h => nomatch h
  | a + 1, b + 1, h => by
      simp only [Nat.pow_succ]
      have ih := two_pow_mono (a := a) (b := b) (by omega)
      omega

private theorem two_pow_mul (m : Nat) : ∀ k : Nat, 2 ^ (m * k) = (2 ^ m) ^ k
  | 0 => by simp
  | k + 1 => by
      rw [Nat.mul_succ, Nat.pow_add, Nat.pow_succ, two_pow_mul m k]

private theorem le_cdiv_mul (b k : Nat) (hk : 1 ≤ k) :
    b ≤ Uniform2752InteriorBandValue.cdiv b k * k := by
  unfold Uniform2752InteriorBandValue.cdiv
  have hdiv := Nat.div_add_mod (b + k - 1) k
  have hmod := Nat.mod_lt (b + k - 1) (by omega : 0 < k)
  rw [Nat.mul_comm] at hdiv
  omega

private theorem zero_pow_pos : ∀ {k : Nat}, 1 ≤ k → 0 ^ k = 0
  | 0, h => nomatch h
  | k + 1, _ => by simp [Nat.pow_succ]

private theorem rootAux_bracket (n k : Nat) :
    ∀ (m lo hi : Nat),
      lo < hi → lo ^ k < n → n ≤ hi ^ k → hi - lo ≤ 2 ^ m →
      1 ≤ rootAux n k (m + 1) lo hi ∧
        (rootAux n k (m + 1) lo hi - 1) ^ k < n ∧
        n ≤ (rootAux n k (m + 1) lo hi) ^ k
  | 0, lo, hi, hlt, hlo, hhi, hgap => by
      have h1 : 2 ^ 0 = 1 := rfl
      have hnlt : ¬ (lo + 1 < hi) := by omega
      simp only [rootAux, hnlt, ite_false]
      refine ⟨by omega, ?_, hhi⟩
      have hsub : hi - 1 = lo := by omega
      rw [hsub]
      exact hlo
  | m + 1, lo, hi, hlt, hlo, hhi, hgap => by
      have hpow : 2 ^ (m + 1) = 2 ^ m * 2 := rfl
      by_cases hstep : lo + 1 < hi
      · have hmid_lo : lo < (lo + hi) / 2 := by omega
        have hmid_hi : (lo + hi) / 2 < hi := by omega
        have hgap1 : (lo + hi) / 2 - lo ≤ 2 ^ m := by omega
        have hgap2 : hi - (lo + hi) / 2 ≤ 2 ^ m := by omega
        by_cases hle : n ≤ ((lo + hi) / 2) ^ k
        · have ih := rootAux_bracket n k m lo ((lo + hi) / 2) hmid_lo hlo hle hgap1
          simpa only [rootAux, hstep, ite_true, hle] using ih
        · have hgt : ((lo + hi) / 2) ^ k < n := Nat.lt_of_not_ge hle
          have ih := rootAux_bracket n k m ((lo + hi) / 2) hi hmid_hi hgt hhi hgap2
          simpa only [rootAux, hstep, ite_true, hle, ite_false] using ih
      · simp only [rootAux, hstep, ite_false]
        refine ⟨by omega, ?_, hhi⟩
        have hsub : hi - 1 = lo := by omega
        rw [hsub]
        exact hlo

theorem root_zero (k : Nat) : root 0 k = 1 := by
  unfold root bitLength Uniform2752InteriorBandValue.cdiv
  simp only [ite_true, Nat.zero_add]
  have hdiv : (k - 1) / k = 0 := by
    cases k with
    | zero => rfl
    | succ k' => exact Nat.div_eq_of_lt (by omega)
  rw [hdiv]
  rfl

theorem root_eq_of_bracket {n k r : Nat}
    (hn : 0 < n) (hk : 1 ≤ k) (hr : 1 ≤ r)
    (hlo : (r - 1) ^ k < n) (hhi : n ≤ r ^ k) :
    root n k = r := by
  unfold root
  dsimp only []
  let m := Uniform2752InteriorBandValue.cdiv (bitLength n) k
  have hne : n ≠ 0 := by omega
  have hbl : bitLength n = Nat.log2 n + 1 := by simp [bitLength, hne]
  have hlt_bl : n < 2 ^ bitLength n := by
    rw [hbl]
    exact (Nat.log2_lt hne).mp (Nat.lt_succ_self _)
  have hmk : bitLength n ≤ m * k := le_cdiv_mul (bitLength n) k hk
  have hn_hi : n ≤ (2 ^ m) ^ k := by
    rw [← two_pow_mul m k]
    exact Nat.le_of_lt (Nat.lt_of_lt_of_le hlt_bl (two_pow_mono hmk))
  have h0_lt : 0 < 2 ^ m := two_pow_pos m
  have h0_pow : 0 ^ k < n := by rw [zero_pow_pos hk]; exact hn
  obtain ⟨h1, hb_lo, hb_hi⟩ :=
    rootAux_bracket n k m 0 (2 ^ m) h0_lt h0_pow hn_hi (by omega)
  change rootAux n k (m + 1) 0 (2 ^ m) = r
  generalize rootAux n k (m + 1) 0 (2 ^ m) = h at h1 hb_lo hb_hi
  by_cases hlt1 : h < r
  · have hle1 : h ^ k ≤ (r - 1) ^ k := pow_mono (by omega : h ≤ r - 1) k
    omega
  · by_cases hlt2 : r < h
    · have hle2 : r ^ k ≤ (h - 1) ^ k := pow_mono (by omega : r ≤ h - 1) k
      omega
    · omega

/-- Checked candidate wrapper for `Price.root n k`: verifies the exact bracket
`(r - 1)^k < n ≤ r^k` for `n > 0, k ≥ 1` (`1` at `n = 0`) and falls back to the
reference `Price.root n k` on `k = 0` or any failed check. -/
def rootFast (cand : Nat → Nat → Nat) (n k : Nat) : Nat :=
  if n = 0 then 1
  else if 1 ≤ k then
    let r := cand n k
    if 1 ≤ r ∧ (r - 1) ^ k < n ∧ n ≤ r ^ k then r else root n k
  else root n k

theorem rootFast_eq_root (cand : Nat → Nat → Nat) (n k : Nat) :
    rootFast cand n k = root n k := by
  unfold rootFast
  by_cases hn : n = 0
  · subst hn; simp [root_zero]
  · simp only [hn, ite_false]
    by_cases hk : 1 ≤ k
    · simp only [hk, ite_true]
      by_cases hbr : 1 ≤ cand n k ∧ (cand n k - 1) ^ k < n ∧ n ≤ (cand n k) ^ k
      · simp only [hbr]
        exact (root_eq_of_bracket (by omega) hk hbr.1 hbr.2.1 hbr.2.2).symm
      · simp [hbr]
    · simp [hk]

/-! ### 3. Complete-argument-keyed `Price.price` and `Rates.rates` memoization (§4.1) -/

/-- Complete-argument key for `Price.price P T y` (including all fields of `P` and `T`). -/
abbrev PriceConstsKey := Nat × Nat × Nat × Nat × Nat × List Nat × Nat
abbrev ColumnKey      := Nat × Nat × List (List Nat × Nat)
abbrev TariffKey      := List Fee × List ColumnKey
abbrev PriceFullKey   := PriceConstsKey × TariffKey × List Nat

def toPriceConstsKey (P : Uniform2752InteriorBandPrice.Consts) : PriceConstsKey :=
  (P.alpha, P.prices, P.weight, P.unit, P.common, P.shape, P.cost)

def ofPriceConstsKey (k : PriceConstsKey) : Uniform2752InteriorBandPrice.Consts :=
  ⟨k.1, k.2.1, k.2.2.1, k.2.2.2.1, k.2.2.2.2.1, k.2.2.2.2.2.1, k.2.2.2.2.2.2⟩

theorem ofPriceConstsKey_toPriceConstsKey (P : Uniform2752InteriorBandPrice.Consts) :
    ofPriceConstsKey (toPriceConstsKey P) = P := by
  cases P; rfl

def toTariffKey (T : Tariff) : TariffKey :=
  (T.fees, T.columns.map fun c => (c.count, c.shift, c.pairs))

def ofTariffKey (k : TariffKey) : Tariff :=
  ⟨k.1, k.2.map fun c => ⟨c.1, c.2.1, c.2.2⟩⟩

theorem ofTariffKey_toTariffKey (T : Tariff) : ofTariffKey (toTariffKey T) = T := by
  cases T with
  | mk fees cols =>
      simp only [toTariffKey, ofTariffKey, List.map_map]
      congr 1
      induction cols with
      | nil => rfl
      | cons c cs ih => cases c; simp [Function.comp, ih]

def evalPriceKey (k : PriceFullKey) : List Nat × Nat :=
  price (ofPriceConstsKey k.1) (ofTariffKey k.2.1) k.2.2

abbrev PriceCache := Memo PriceFullKey (List Nat × Nat)

def priceMemo (P : Uniform2752InteriorBandPrice.Consts) (T : Tariff) (y : List Nat)
    (mc : PriceCache) : (List Nat × Nat) × PriceCache :=
  Memo.get evalPriceKey mc (toPriceConstsKey P, toTariffKey T, y)

theorem priceMemo_spec (P : Uniform2752InteriorBandPrice.Consts) (T : Tariff) (y : List Nat)
    {mc : PriceCache} (hmc : Memo.Valid evalPriceKey mc) :
    (priceMemo P T y mc).1 = price P T y ∧
      Memo.Valid evalPriceKey (priceMemo P T y mc).2 := by
  unfold priceMemo
  obtain ⟨hr, hs'⟩ := Memo.get_spec evalPriceKey hmc (toPriceConstsKey P, toTariffKey T, y)
  refine ⟨?_, hs'⟩
  rw [hr]
  simp only [evalPriceKey, ofPriceConstsKey_toPriceConstsKey, ofTariffKey_toTariffKey]

def perFlagMemo (K : Uniform2752InteriorBandRates.Consts)
    (P : Uniform2752InteriorBandPrice.Consts)
    (I : Uniform2752InteriorBandRates.Inputs)
    (sel : List (List Nat)) (t flags : Nat) (mc : PriceCache) :
    (List Nat × (Nat × Nat)) × PriceCache :=
  let block := t / 4
  let stop := if t < I.j then t + 2 else min 46 (t + 10)
  let v := (List.range (stop - t)).map fun i => site K I sel (t + i) block flags false
  if t < I.j then
    let count := (v.filter (· ≠ 0)).length
    let a := (if count = 2 then [K.alpha / 2, K.alpha / 2]
      else [0, if count = 0 then 0 else K.alpha]) ++ List.replicate 8 0
    ((a, (Uniform2752InteriorBandRates.cdiv (vmax v * count * K.cost) K.unit, vmax v)), mc)
  else if t ≤ 35 then
    let x := v.getD 9 0 :: (List.range 7).map fun i => max (v.getD (8 - i) 0) (v.getD (9 - i) 0)
    let y := ((v.take 2) ++ x).map (max K.u)
    let pkey : PriceFullKey := (toPriceConstsKey P, toTariffKey (I.tariffOf (I.cover.getD t 0)), y)
    let r := Memo.get evalPriceKey mc pkey
    ((r.1.1, (r.1.2, vmax v)), r.2)
  else
    ((zero10, (complete K.cost K.unit (44 - t) (vmax (v.drop 2)) +
      Uniform2752InteriorBandRates.cdiv ((v.take 2).foldl (· + ·) 0 * K.cost) K.unit,
      vmax v)), mc)

def perMemo (K : Uniform2752InteriorBandRates.Consts)
    (P : Uniform2752InteriorBandPrice.Consts)
    (I : Uniform2752InteriorBandRates.Inputs)
    (sel : List (List Nat)) (t : Nat) (mc : PriceCache) :
    List (List Nat × (Nat × Nat)) × PriceCache :=
  if t = I.j then (List.replicate 8 (zero10, (K.cost, K.unit)), mc)
  else Memo.map (perFlagMemo K P I sel t) (List.range 8) mc

theorem perMemo_spec (K : Uniform2752InteriorBandRates.Consts)
    (P : Uniform2752InteriorBandPrice.Consts)
    (I : Uniform2752InteriorBandRates.Inputs) (sel : List (List Nat)) (t : Nat)
    {mc : PriceCache} (hmc : Memo.Valid evalPriceKey mc) :
    (perMemo K P I sel t mc).1 = per K P I sel t ∧
      Memo.Valid evalPriceKey (perMemo K P I sel t mc).2 := by
  unfold perMemo per
  by_cases htj : t = I.j
  · simp [htj, hmc]
  · simp only [if_neg htj]
    refine Memo.map_spec (Memo.Valid evalPriceKey) _
      (perFlagMemo K P I sel t) ?_ (List.range 8) mc hmc
    intro flags s hs
    unfold perFlagMemo
    by_cases hlt : t < I.j
    · simp [hlt, hs]
    · by_cases hle : t ≤ 35
      · simp only [if_neg hlt, if_pos hle]
        obtain ⟨hr, hs'⟩ := Memo.get_spec evalPriceKey hs _
        refine ⟨?_, hs'⟩
        rw [hr]
        simp only [evalPriceKey, ofPriceConstsKey_toPriceConstsKey, ofTariffKey_toTariffKey]
      · simp [hlt, hle, hs]

def stepMemo (K : Uniform2752InteriorBandRates.Consts)
    (P : Uniform2752InteriorBandPrice.Consts)
    (I : Uniform2752InteriorBandRates.Inputs)
    (S : State) (t : Nat) (mc : PriceCache) : State × PriceCache :=
  let r := perMemo K P I S.sel t mc
  (⟨if t ≤ 35 then S.sel ++ [zmax (r.1.map (·.1))] else S.sel, S.charges ++ [r.1.map (·.2)]⟩, r.2)

def ratesMemo (K : Uniform2752InteriorBandRates.Consts)
    (P : Uniform2752InteriorBandPrice.Consts)
    (I : Uniform2752InteriorBandRates.Inputs)
    (mc : PriceCache) : Rates × PriceCache :=
  let r := Memo.foldl (stepMemo K P I) (List.range 44) ⟨[], []⟩ mc
  (finish K I r.1.sel r.1.charges, r.2)

theorem ratesMemo_spec (K : Uniform2752InteriorBandRates.Consts)
    (P : Uniform2752InteriorBandPrice.Consts)
    (I : Uniform2752InteriorBandRates.Inputs) {mc : PriceCache}
    (hmc : Memo.Valid evalPriceKey mc) :
    (ratesMemo K P I mc).1 = Uniform2752InteriorBandRates.rates K P I ∧
      Memo.Valid evalPriceKey (ratesMemo K P I mc).2 := by
  unfold ratesMemo Uniform2752InteriorBandRates.rates
  have hfold := Memo.foldl_spec (Memo.Valid evalPriceKey)
    (Uniform2752InteriorBandRates.step K P I)
    (stepMemo K P I)
    (fun S t s hs => by
      obtain ⟨hp, hs'⟩ := perMemo_spec K P I S.sel t hs
      exact ⟨by simp [stepMemo, Uniform2752InteriorBandRates.step, hp], hs'⟩)
    (List.range 44) ⟨[], []⟩ mc hmc
  exact ⟨by dsimp only []; rw [hfold.1], hfold.2⟩

/-! ### 4. Complete-argument-keyed `Core.core`, `Core.tail`, and `Matrix` memoization (§4.1) -/

abbrev CoreConstsKey := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat
abbrev CoreInKey     := Nat × Nat × List Nat × Nat × Nat × Nat × List MaskTab
abbrev CoreFullKey   := CoreConstsKey × CoreInKey

def toCoreConstsKey (K : Uniform2752InteriorBandCore.Consts) : CoreConstsKey :=
  (K.arrivals, K.order, K.den, K.u, K.field, K.small, K.ratio, K.mass, K.b)

def ofCoreConstsKey (k : CoreConstsKey) : Uniform2752InteriorBandCore.Consts :=
  ⟨k.1, k.2.1, k.2.2.1, k.2.2.2.1, k.2.2.2.2.1, k.2.2.2.2.2.1,
   k.2.2.2.2.2.2.1, k.2.2.2.2.2.2.2.1, k.2.2.2.2.2.2.2.2⟩

theorem ofCoreConstsKey_toCoreConstsKey (K : Uniform2752InteriorBandCore.Consts) :
    ofCoreConstsKey (toCoreConstsKey K) = K := by
  cases K; rfl

def toCoreInKey (C : CoreIn) : CoreInKey :=
  (C.k, C.after, C.sites, C.force, C.hi, C.lo, C.tabs)

def ofCoreInKey (k : CoreInKey) : CoreIn :=
  ⟨k.1, k.2.1, k.2.2.1, k.2.2.2.1, k.2.2.2.2.1, k.2.2.2.2.2.1, k.2.2.2.2.2.2⟩

theorem ofCoreInKey_toCoreInKey (C : CoreIn) : ofCoreInKey (toCoreInKey C) = C := by
  cases C; rfl

def evalCoreKey (k : CoreFullKey) : Option (List CoreRow) :=
  core (ofCoreConstsKey k.1) (ofCoreInKey k.2)

abbrev CoreCache := Memo CoreFullKey (Option (List CoreRow))

def coreMemo (K : Uniform2752InteriorBandCore.Consts) (C : CoreIn)
    (cc : CoreCache) : Option (List CoreRow) × CoreCache :=
  Memo.get evalCoreKey cc (toCoreConstsKey K, toCoreInKey C)

theorem coreMemo_spec (K : Uniform2752InteriorBandCore.Consts) (C : CoreIn)
    {cc : CoreCache} (hcc : Memo.Valid evalCoreKey cc) :
    (coreMemo K C cc).1 = core K C ∧ Memo.Valid evalCoreKey (coreMemo K C cc).2 := by
  unfold coreMemo
  obtain ⟨hr, hs'⟩ := Memo.get_spec evalCoreKey hcc (toCoreConstsKey K, toCoreInKey C)
  refine ⟨?_, hs'⟩
  rw [hr]
  simp only [evalCoreKey, ofCoreConstsKey_toCoreConstsKey, ofCoreInKey_toCoreInKey]

abbrev TailInKey   := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat
abbrev TailFullKey := CoreConstsKey × TailInKey

def toTailInKey (T : TailIn) : TailInKey :=
  (T.k, T.l, T.before, T.after, T.support, T.force, T.hi, T.lo)

def ofTailInKey (k : TailInKey) : TailIn :=
  ⟨k.1, k.2.1, k.2.2.1, k.2.2.2.1, k.2.2.2.2.1, k.2.2.2.2.2.1, k.2.2.2.2.2.2.1, k.2.2.2.2.2.2.2⟩

theorem ofTailInKey_toTailInKey (T : TailIn) : ofTailInKey (toTailInKey T) = T := by
  cases T; rfl

def evalTailKey (k : TailFullKey) : List TailRow :=
  tail (ofCoreConstsKey k.1) (ofTailInKey k.2)

abbrev TailCache := Memo TailFullKey (List TailRow)

def tailMemo (K : Uniform2752InteriorBandCore.Consts) (T : TailIn)
    (tc : TailCache) : List TailRow × TailCache :=
  Memo.get evalTailKey tc (toCoreConstsKey K, toTailInKey T)

theorem tailMemo_spec (K : Uniform2752InteriorBandCore.Consts) (T : TailIn)
    {tc : TailCache} (htc : Memo.Valid evalTailKey tc) :
    (tailMemo K T tc).1 = tail K T ∧ Memo.Valid evalTailKey (tailMemo K T tc).2 := by
  unfold tailMemo
  obtain ⟨hr, hs'⟩ := Memo.get_spec evalTailKey htc (toCoreConstsKey K, toTailInKey T)
  refine ⟨?_, hs'⟩
  rw [hr]
  simp only [evalTailKey, ofCoreConstsKey_toCoreConstsKey, ofTailInKey_toTailInKey]

abbrev IntKey := Bool × Nat

def toIntKey : Int → IntKey
  | Int.ofNat n   => (true, n)
  | Int.negSucc n => (false, n)

def ofIntKey : IntKey → Int
  | (true, n)  => Int.ofNat n
  | (false, n) => Int.negSucc n

theorem ofIntKey_toIntKey (z : Int) : ofIntKey (toIntKey z) = z := by
  cases z <;> rfl

abbrev SlotKey      := Nat × Nat
abbrev MatConstsKey := Nat × Nat × Nat × Nat
abbrev MatInKey     :=
  Nat × Nat × Bool × List Nat × List SlotKey × IntKey × Bool × Nat × List CoreRow × List TailRow
abbrev MatFullKey   := MatConstsKey × MatInKey

def toMatConstsKey (K : Uniform2752InteriorBandMatrix.Consts) : MatConstsKey :=
  (K.cost, K.ratio, K.u, K.scale)

def ofMatConstsKey (k : MatConstsKey) : Uniform2752InteriorBandMatrix.Consts :=
  ⟨k.1, k.2.1, k.2.2.1, k.2.2.2⟩

theorem ofMatConstsKey_toMatConstsKey (K : Uniform2752InteriorBandMatrix.Consts) :
    ofMatConstsKey (toMatConstsKey K) = K := by
  cases K; rfl

def toMatInKey (M : MatIn) : MatInKey :=
  (M.k, M.l, M.book0, M.sites, M.slots.map (fun s => (s.fee, s.maximum)),
   toIntKey M.rel, M.last, M.free, M.core, M.tail)

def ofMatInKey (k : MatInKey) : MatIn :=
  ⟨k.1, k.2.1, k.2.2.1, k.2.2.2.1, k.2.2.2.2.1.map (fun s => ⟨s.1, s.2⟩),
   ofIntKey k.2.2.2.2.2.1, k.2.2.2.2.2.2.1, k.2.2.2.2.2.2.2.1,
   k.2.2.2.2.2.2.2.2.1, k.2.2.2.2.2.2.2.2.2⟩

theorem ofMatInKey_toMatInKey (M : MatIn) : ofMatInKey (toMatInKey M) = M := by
  cases M with
  | mk k l book0 sites slots rel last free coreRows tailRows =>
      simp only [toMatInKey, ofMatInKey, ofIntKey_toIntKey, List.map_map]
      congr 1
      induction slots with
      | nil => rfl
      | cons s ss ih => cases s; simp [Function.comp, ih]

def evalMatrixKey (k : MatFullKey) : Op :=
  matrix (ofMatConstsKey k.1) (ofMatInKey k.2)

abbrev MatrixCache := Memo MatFullKey Op

def matrixMemo (K : Uniform2752InteriorBandMatrix.Consts) (M : MatIn)
    (mc : MatrixCache) : Op × MatrixCache :=
  Memo.get evalMatrixKey mc (toMatConstsKey K, toMatInKey M)

theorem matrixMemo_spec (K : Uniform2752InteriorBandMatrix.Consts) (M : MatIn)
    {mc : MatrixCache} (hmc : Memo.Valid evalMatrixKey mc) :
    (matrixMemo K M mc).1 = matrix K M ∧ Memo.Valid evalMatrixKey (matrixMemo K M mc).2 := by
  unfold matrixMemo
  obtain ⟨hr, hs'⟩ := Memo.get_spec evalMatrixKey hmc (toMatConstsKey K, toMatInKey M)
  refine ⟨?_, hs'⟩
  rw [hr]
  simp only [evalMatrixKey, ofMatConstsKey_toMatConstsKey, ofMatInKey_toMatInKey]

def flagToBlockMemo (K : Uniform2752InteriorBandMatrix.Consts) (F : FlagSrc)
    (mc : MatrixCache) : Uniform2752InteriorBandValue.FlagIn × MatrixCache :=
  let r1 := matrixMemo K F.plain mc
  let r2 := Memo.map (fun (p : Nat × MatIn) s =>
    let r := matrixMemo K p.2 s
    ((p.1, r.1), r.2)) F.locals r1.2
  (⟨F.f, r1.1, r2.1, F.mix⟩, r2.2)

theorem flagToBlockMemo_spec (K : Uniform2752InteriorBandMatrix.Consts) (F : FlagSrc)
    {mc : MatrixCache} (hmc : Memo.Valid evalMatrixKey mc) :
    (flagToBlockMemo K F mc).1 =
      ⟨F.f, matrix K F.plain, F.locals.map (fun p => (p.1, matrix K p.2)), F.mix⟩ ∧
      Memo.Valid evalMatrixKey (flagToBlockMemo K F mc).2 := by
  unfold flagToBlockMemo
  obtain ⟨h1, hs1⟩ := matrixMemo_spec K F.plain hmc
  obtain ⟨h2, hs2⟩ := Memo.map_spec (Memo.Valid evalMatrixKey)
    (fun (p : Nat × MatIn) => (p.1, matrix K p.2))
    (fun (p : Nat × MatIn) s =>
      let r := matrixMemo K p.2 s
      ((p.1, r.1), r.2))
    (fun p s hs => by
      obtain ⟨hp, hsp⟩ := matrixMemo_spec K p.2 hs
      exact ⟨by simp [hp], hsp⟩)
    F.locals (matrixMemo K F.plain mc).2 hs1
  exact ⟨by simp [h1, h2], hs2⟩

def toBlockMemo (K : Uniform2752InteriorBandMatrix.Consts) (B : BlockSrc)
    (mc : MatrixCache) : BlockIn × MatrixCache :=
  let r := Memo.map (flagToBlockMemo K) B.flags mc
  (⟨B.first, r.1⟩, r.2)

theorem toBlockMemo_spec (K : Uniform2752InteriorBandMatrix.Consts) (B : BlockSrc)
    {mc : MatrixCache} (hmc : Memo.Valid evalMatrixKey mc) :
    (toBlockMemo K B mc).1 = toBlock K B ∧
      Memo.Valid evalMatrixKey (toBlockMemo K B mc).2 := by
  unfold toBlockMemo toBlock
  obtain ⟨h1, hs1⟩ := Memo.map_spec (Memo.Valid evalMatrixKey)
    (fun F : FlagSrc =>
      (⟨F.f, matrix K F.plain, F.locals.map (fun p => (p.1, matrix K p.2)), F.mix⟩ :
        Uniform2752InteriorBandValue.FlagIn))
    (flagToBlockMemo K)
    (fun F _ hs => flagToBlockMemo_spec K F hs)
    B.flags mc hmc
  exact ⟨by simp [h1], hs1⟩

def valueMemo (K : Uniform2752InteriorBandMatrix.Consts) (den front : Nat)
    (T0 T4 : Vec) (blocks : List BlockSrc) (initial : List Nat)
    (mc : MatrixCache) : Option Nat × MatrixCache :=
  let r := Memo.map (toBlockMemo K) blocks mc
  (Uniform2752InteriorBandValue.value den front T0 T4 r.1 initial, r.2)

theorem valueMemo_spec (K : Uniform2752InteriorBandMatrix.Consts) (den front : Nat)
    (T0 T4 : Vec) (blocks : List BlockSrc) (initial : List Nat)
    {mc : MatrixCache} (hmc : Memo.Valid evalMatrixKey mc) :
    (valueMemo K den front T0 T4 blocks initial mc).1 =
      Uniform2752InteriorBandMatrix.value K den front T0 T4 blocks initial ∧
      Memo.Valid evalMatrixKey (valueMemo K den front T0 T4 blocks initial mc).2 := by
  unfold valueMemo Uniform2752InteriorBandMatrix.value
  obtain ⟨h1, hs1⟩ := Memo.map_spec (Memo.Valid evalMatrixKey)
    (toBlock K) (toBlockMemo K)
    (fun B _ hs => toBlockMemo_spec K B hs)
    blocks mc hmc
  exact ⟨by simp [h1], hs1⟩

/-! ### 5. Option-preserving inductive shard accumulator (§4.3) -/

def shardSumAux {α σ : Type} (eval1 : α → σ → Option Nat × σ) :
    List α → Nat → σ → Option Nat
  | [], acc, _      => some acc
  | b :: bs, acc, s =>
      let (oy, s') := eval1 b s
      match oy with
      | none   => none
      | some y => shardSumAux eval1 bs (acc + y) s'

theorem shardSumAux_spec {α σ : Type} (Inv : σ → Prop)
    (fastEval : α → Option Nat) (eval1 : α → σ → Option Nat × σ)
    (heval : ∀ b s, Inv s → (eval1 b s).1 = fastEval b ∧ Inv (eval1 b s).2) :
    ∀ (bs : List α) (acc : Nat) (s : σ) (tot : Nat),
      Inv s → shardSumAux eval1 bs acc s = some tot →
        (∀ b ∈ bs, ∃ y, fastEval b = some y) ∧
        acc + (bs.map fun b => (fastEval b).getD 0).sum = tot
  | [], acc, _, tot, _, h => by
      simp only [shardSumAux, Option.some.injEq] at h
      exact ⟨(fun _ hm => nomatch hm), by rw [List.map_nil, List.sum_nil]; omega⟩
  | b :: bs, acc, s, tot, hs, h => by
      obtain ⟨hb, hs'⟩ := heval b s hs
      simp only [shardSumAux] at h
      cases hoy : (eval1 b s).1 with
      | none => simp [hoy] at h
      | some y =>
          simp only [hoy] at h
          have hrv : fastEval b = some y := hb.symm.trans hoy
          obtain ⟨hall, hsum⟩ :=
            shardSumAux_spec Inv fastEval eval1 heval bs (acc + y) (eval1 b s).2 tot hs' h
          refine ⟨fun b' hb' => ?_, ?_⟩
          · rcases List.mem_cons.mp hb' with rfl | hmem
            · exact ⟨y, hrv⟩
            · exact hall b' hmem
          · rw [List.map_cons, List.sum_cons, hrv, Option.getD_some]
            omega

/-- Corollary directly equating `(bs.map kernel).sum` to `tot` and delivering
`∀ b ∈ bs, ∃ y, fastEval b = some y` whenever `kernel b = (fastEval b).getD 0`. -/
theorem shardSumAux_kernel_spec {α σ : Type} (Inv : σ → Prop)
    (fastEval : α → Option Nat) (kernel : α → Nat)
    (hker : ∀ b, kernel b = (fastEval b).getD 0)
    (eval1 : α → σ → Option Nat × σ)
    (heval : ∀ b s, Inv s → (eval1 b s).1 = fastEval b ∧ Inv (eval1 b s).2)
    (bs : List α) (s : σ) (tot : Nat)
    (hs : Inv s) (h : shardSumAux eval1 bs 0 s = some tot) :
    (∀ b ∈ bs, ∃ y, fastEval b = some y) ∧ (bs.map kernel).sum = tot := by
  obtain ⟨hall, hsum⟩ := shardSumAux_spec Inv fastEval eval1 heval bs 0 s tot hs h
  have hmap : bs.map kernel = bs.map (fun b => (fastEval b).getD 0) :=
    List.map_congr_left fun b _ => hker b
  rw [Nat.zero_add] at hsum
  exact ⟨hall, by rw [hmap, hsum]⟩

/-- Uncached specialization of `shardSumAux` (`σ = Unit`, `Inv _ := True`). -/
def shardSumUncached {α : Type} (fastEval : α → Option Nat) (bs : List α) : Option Nat :=
  shardSumAux (fun b (_ : Unit) => (fastEval b, ())) bs 0 ()

theorem shardSumUncached_spec {α : Type} (fastEval : α → Option Nat)
    (kernel : α → Nat) (hker : ∀ b, kernel b = (fastEval b).getD 0)
    (bs : List α) (tot : Nat)
    (h : shardSumUncached fastEval bs = some tot) :
    (∀ b ∈ bs, ∃ y, fastEval b = some y) ∧ (bs.map kernel).sum = tot :=
  shardSumAux_kernel_spec (fun _ : Unit => True) fastEval kernel hker
    (fun b _ => (fastEval b, ())) (fun _ _ _ => ⟨rfl, trivial⟩) bs () tot trivial h

#print axioms Memo.get_spec
#print axioms Memo.map_spec
#print axioms Memo.foldl_spec
#print axioms root_zero
#print axioms root_eq_of_bracket
#print axioms rootFast_eq_root
#print axioms priceMemo_spec
#print axioms perMemo_spec
#print axioms ratesMemo_spec
#print axioms coreMemo_spec
#print axioms tailMemo_spec
#print axioms matrixMemo_spec
#print axioms toBlockMemo_spec
#print axioms valueMemo_spec
#print axioms shardSumAux_spec
#print axioms shardSumAux_kernel_spec
#print axioms shardSumUncached_spec

end Uniform2752InteriorBandShardMemo
