import Uniform2752FinalPProductCellTableC
import Uniform2754ChainCompactFields
import Uniform2752FinalPGuardHistReplay
import Mathlib.Tactic.Eval

set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.CellCommon

set_option Elab.async false

open Finset
open Uniform2754.ChainCompact
open Short2755.Primary.RootGame
open Short2755.Primary.RateAudit
open Short2755.Primary.RootGame.Alias29
set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

abbrev R144 : ℕ := 2 ^ 144

/-- Force `Nat` argument to a canonical numeral before passing to `f` for WHNF cache sharing. -/
def canonNat {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  match n with
  | 0 => f 0
  | m + 1 => f (m + 1)

theorem canonNat_eq {α : Type} (n : ℕ) (f : ℕ → α) : canonNat n f = f n := by
  cases n <;> rfl

inductive NatBank where
  | zero : ℕ → NatBank
  | bit : NatBank → NatBank → NatBank
deriving DecidableEq, Lean.ToExpr

def NatBank.get : NatBank → ℕ → ℕ
  | .zero x, _ => x
  | .bit l r, n => if n % 2 = 0 then l.get (n / 2) else r.get (n / 2)

def NatBank.build (f : ℕ → ℕ) : ℕ → ℕ → ℕ → NatBank
  | 0, base, _ => .zero (f base)
  | d + 1, base, stride =>
      .bit (NatBank.build f d base (2 * stride)) (NatBank.build f d (base + stride) (2 * stride))

theorem natBank_bit_eq {l₁ l₂ r₁ r₂ : NatBank} (hl : l₁ = l₂) (hr : r₁ = r₂) :
    NatBank.bit l₁ r₁ = NatBank.bit l₂ r₂ := by
  cases hl; cases hr; rfl

inductive PairBank where
  | empty : PairBank
  | zero : ℕ → ℕ → PairBank
  | bit : PairBank → PairBank → PairBank
deriving DecidableEq, Lean.ToExpr

def PairBank.get : PairBank → ℕ → ℕ × ℕ
  | .empty, _ => (0, 0)
  | .zero t p, _ => (t, p)
  | .bit l r, n => if n % 2 = 0 then l.get (n / 2) else r.get (n / 2)

def PairBank.mkLeaf (v : ℕ × ℕ) : PairBank :=
  if v.1 = 0 ∧ v.2 = 0 then .empty else .zero v.1 v.2

def PairBank.mkBit : PairBank → PairBank → PairBank
  | .empty, .empty => .empty
  | l, r => .bit l r

def PairBank.build (f : ℕ → ℕ × ℕ) : ℕ → ℕ → ℕ → PairBank
  | 0, base, _ => PairBank.mkLeaf (f base)
  | d + 1, base, stride =>
      PairBank.mkBit
        (PairBank.build f d base (2 * stride))
        (PairBank.build f d (base + stride) (2 * stride))

theorem pairBank_mkBit_eq {l₁ l₂ r₁ r₂ : PairBank} (hl : l₁ = l₂) (hr : r₁ = r₂) :
    PairBank.mkBit l₁ r₁ = PairBank.mkBit l₂ r₂ := by
  cases hl; cases hr; rfl

theorem PairBank.mkLeaf_get (v : ℕ × ℕ) (n : ℕ) : (PairBank.mkLeaf v).get n = v := by
  rcases v with ⟨a, b⟩
  unfold PairBank.mkLeaf
  dsimp only
  by_cases h : a = 0 ∧ b = 0
  · rw [if_pos h, h.1, h.2]; rfl
  · rw [if_neg h]; rfl

theorem PairBank.mkBit_get (l r : PairBank) (n : ℕ) :
    (PairBank.mkBit l r).get n = if n % 2 = 0 then l.get (n / 2) else r.get (n / 2) := by
  cases l <;> cases r
  · dsimp only [PairBank.mkBit, PairBank.get]; split_ifs <;> rfl
  all_goals rfl

theorem PairBank.build_get (f : ℕ → ℕ × ℕ) :
    ∀ (d base stride idx : ℕ), idx < 2 ^ d →
      (PairBank.build f d base stride).get idx = f (base + idx * stride)
  | 0, base, stride, idx, h => by
      have h0 : idx = 0 := by omega
      subst h0
      simp only [PairBank.build, PairBank.mkLeaf_get, Nat.zero_mul, Nat.add_zero]
  | d + 1, base, stride, idx, h => by
      have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      have hdiv : idx / 2 < 2 ^ d := by omega
      rw [PairBank.build, PairBank.mkBit_get]
      by_cases he : idx % 2 = 0
      · rw [if_pos he, PairBank.build_get f d base (2 * stride) (idx / 2) hdiv]
        have hid : 2 * (idx / 2) = idx := by omega
        rw [show base + (idx / 2) * (2 * stride) = base + (2 * (idx / 2)) * stride by ring, hid]
      · rw [if_neg he, PairBank.build_get f d (base + stride) (2 * stride) (idx / 2) hdiv]
        have hid : 2 * (idx / 2) + 1 = idx := by omega
        rw [show (base + stride) + (idx / 2) * (2 * stride) =
          base + (2 * (idx / 2) + 1) * stride by ring, hid]

structure CompactEdge where
  a : ℕ
  b : ℕ
  totW : ℕ
  flatW : ℕ
  shifts : List (ℕ × ℕ)
deriving DecidableEq, Lean.ToExpr

inductive EdgeBank where
  | zero : List CompactEdge → EdgeBank
  | bit : EdgeBank → EdgeBank → EdgeBank
deriving DecidableEq, Lean.ToExpr

def EdgeBank.get : EdgeBank → ℕ → List CompactEdge
  | .zero x, _ => x
  | .bit l r, n => if n % 2 = 0 then l.get (n / 2) else r.get (n / 2)

def EdgeBank.build (f : ℕ → List CompactEdge) : ℕ → ℕ → ℕ → EdgeBank
  | 0, base, _ => .zero (f base)
  | d + 1, base, stride =>
      .bit (EdgeBank.build f d base (2 * stride)) (EdgeBank.build f d (base + stride) (2 * stride))

theorem edgeBank_bit_eq {l₁ l₂ r₁ r₂ : EdgeBank} (hl : l₁ = l₂) (hr : r₁ = r₂) :
    EdgeBank.bit l₁ r₁ = EdgeBank.bit l₂ r₂ := by
  cases hl; cases hr; rfl

def ceilDiv (num den : ℕ) : ℕ := (num + den - 1) / den

/-- Pack `s : Mix.State` (`0 ≤ k, x, y, h, w ≤ 9 < 16`) into one 20-bit `Nat` for `eval%` `NatBank`. -/
def packState (s : Mix.State) : ℕ :=
  (s.k <<< 16) + (s.x <<< 12) + (s.y <<< 8) + (s.h <<< 4) + s.w

def unpackState (v : ℕ) : Mix.State :=
  ⟨(v >>> 16) &&& 15, (v >>> 12) &&& 15, (v >>> 8) &&& 15, (v >>> 4) &&& 15, v &&& 15⟩

def getState (sb : NatBank) (rnk : ℕ) : Mix.State :=
  unpackState (sb.get rnk)

/-- All `C(capN + 5, 5)` `Mix.State`s with `Mix.count s ≤ capN` in `Mix.rank capN` order. -/
def genStates (capN : ℕ) : List Mix.State :=
  (List.range (capN + 1)).flatMap fun k =>
    (List.range (capN + 1 - k)).flatMap fun x =>
      (List.range (capN + 1 - k - x)).flatMap fun y =>
        (List.range (capN + 1 - k - x - y)).flatMap fun h =>
          (List.range (capN + 1 - k - x - y - h)).map fun w =>
            ⟨k, x, y, h, w⟩

theorem mem_genStates (capN : ℕ) {s : Mix.State} (hc : Mix.count s ≤ capN) :
    s ∈ genStates capN := by
  rcases s with ⟨k, x, y, h, w⟩
  simp only [Mix.count] at hc
  change k + x + y + h + w ≤ capN at hc
  simp only [genStates, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨k, by omega, x, by omega, y, by omega, h, by omega, w, by omega, rfl⟩

def numStates (capN : ℕ) : ℕ := Nat.choose (capN + 5) 5

def stateBankDepth (capN : ℕ) : ℕ :=
  if capN ≤ 6 then 9 else if capN = 7 then 10 else 11

def buildStateBank (capN : ℕ) : NatBank :=
  let arr := genStates capN
  NatBank.build (fun idx => packState (arr.getD idx ⟨0, 0, 0, 0, 0⟩)) (stateBankDepth capN) 0 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 1000000 in
def stateByRank6 : NatBank := eval% buildStateBank 6

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 1000000 in
def stateByRank7 : NatBank := eval% buildStateBank 7

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 1000000 in
def stateByRank8 : NatBank := eval% buildStateBank 8

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 1000000 in
def stateByRank9 : NatBank := eval% buildStateBank 9

def stateByRankOf (capN : ℕ) : NatBank :=
  if capN ≤ 6 then stateByRank6
  else if capN = 7 then stateByRank7
  else if capN = 8 then stateByRank8
  else stateByRank9

def checkRankInv (capN : ℕ) (sb : NatBank) : Bool :=
  (genStates capN).all fun s =>
    let r := Mix.rank capN s
    decide (r < numStates capN) && decide (getState sb r = s)

theorem checkRankInv6_ok : checkRankInv 6 stateByRank6 = true := by decide +kernel
theorem checkRankInv7_ok : checkRankInv 7 stateByRank7 = true := by decide +kernel
theorem checkRankInv8_ok : checkRankInv 8 stateByRank8 = true := by decide +kernel
theorem checkRankInv9_ok : checkRankInv 9 stateByRank9 = true := by decide +kernel

theorem checkRankInvOf_ok (capN : ℕ) (h6 : 6 ≤ capN) (h9 : capN ≤ 9) :
    checkRankInv capN (stateByRankOf capN) = true := by
  have hcases : capN = 6 ∨ capN = 7 ∨ capN = 8 ∨ capN = 9 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact checkRankInv6_ok
  · exact checkRankInv7_ok
  · exact checkRankInv8_ok
  · exact checkRankInv9_ok

theorem rank_state_inv {capN : ℕ} {sb : NatBank} (hinv : checkRankInv capN sb = true)
    {s : Mix.State} (hc : Mix.count s ≤ capN) :
    Mix.rank capN s < numStates capN ∧ getState sb (Mix.rank capN s) = s := by
  unfold checkRankInv at hinv
  rw [List.all_eq_true] at hinv
  have hs := hinv s (mem_genStates capN hc)
  simpa [Bool.and_eq_true, decide_eq_true_eq] using hs

def supportedB (q j : ℕ) (s : Mix.State) : Bool :=
  decide (j ≤ 11) && decide (s.k ≤ min q 8) && decide (Mix.count s ≤ min q 9) &&
  (if j = 0 then decide (1 ≤ s.k ∧ s.x = 0 ∧ s.y = 0 ∧ s.h = 0 ∧ s.w = 0)
   else if j = 1 then decide (s.h = 0 ∧ s.w = 0)
   else if j = 2 then decide (s.w = 0)
   else if j = 3 ∨ j = 11 then true
   else decide (s.w = 0 ∨ s.w = min q 9 - s.k - s.x - s.y - s.h))

theorem supportedB_iff (q j : ℕ) (s : Mix.State) :
    supportedB q j s = true ↔ Supported q j s := by
  unfold supportedB Supported
  by_cases h0 : j = 0
  · simp [h0, and_assoc]
  · by_cases h1 : j = 1
    · simp [h0, h1, and_assoc]
    · by_cases h2 : j = 2
      · simp [h0, h1, h2, and_assoc]
      · by_cases h3 : j = 3 ∨ j = 11
        · simp [h0, h1, h2, h3, and_assoc]
        · simp [h0, h1, h2, h3, and_assoc]

/-- Exact 1,020-target guard first moments `μ_{k, t} = num / den` (`1` outside `k < 4 ∧ t < 4`). -/
def guardMean : ℕ → ℕ → ℕ × ℕ
  | 0, 0 => (0, 1)
  | 0, 1 => (0, 1)
  | 0, 2 => (1159837, 1193859000)
  | 0, 3 => (87701391913, 4870944720000)
  | 1, 0 => (29, 13005)
  | 1, 1 => (35333777, 1591812000)
  | 1, 2 => (194432008939, 3247296480000)
  | 1, 3 => (6485426722598723, 59620363372800000)
  | 2, 0 => (9842579, 132651000)
  | 2, 1 => (4510080313, 36081072000)
  | 2, 2 => (1776601961793421, 9936727228800000)
  | 2, 3 => (4707955504789361461, 20270923546752000000)
  | 3, 0 => (26923681379, 135304020000)
  | 3, 1 => (411502327536611, 1656121204800000)
  | 3, 2 => (1001913863692141421, 3378487257792000000)
  | 3, 3 => (4242380325774168030721, 12405805210612224000000)
  | _, _ => (1, 1)

private def unpackHist (n : ℕ) (f : ℕ → ℕ) : List (ℕ × ℕ) :=
  (List.range n).filterMap fun x => let c := f x; if c = 0 then none else some (x, c)

private def hist20 : List (ℕ × ℕ) := eval% unpackHist 314 FastPairs.hist20Count
private def hist11 : List (ℕ × ℕ) := eval% unpackHist 314 FastPairs.hist11Count

def guardHist : ℕ → ℕ → Option (ℕ × List (ℕ × ℕ))
  | 1, 0 => some (1020, [(1,64), (2,628), (3,312), (4,16)])
  | 2, 0 => some (1040400, hist20)
  | 1, 1 => some (6242400, hist11)
  | _, _ => none

def guardBase1Num : ℕ := 94919853450949469481625805385629696
def guardBase1Den : ℕ := 405275252185966718763363994010379581451416015625

def computeGuardFee (q k t r : ℕ) : ℕ :=
  let m := guardMean k t
  if r = 0 ∨ k = 0 then ceilDiv (m.1 <<< 244) m.2
  else
    let thN := k * guardBase1Num * (1 <<< r)
    let thD := q * guardBase1Den
    match guardHist k t with
    | some th =>
        let acc := th.2.foldl (fun s xc =>
          let fs := if xc.1 * thD ≤ 2 * thN * 1020 then xc.1 * xc.1 * thD * thD
                    else (xc.1 * thD - thN * 1020) * 4 * thN * 1020
          s + xc.2 * fs) 0
        ceilDiv (acc <<< 244) (th.1 * 4 * thN * thD * 1040400)
    | none =>
        let f1 := if thD ≤ 2 * thN then thD * thD else (thD - thN) * 4 * thN
        ceilDiv ((m.1 * f1) <<< 244) (m.2 * 4 * thN * thD)

def guardIdx (k t r : ℕ) : ℕ := (k * 5 + t) * 49 + r

def guardFeeLeaf (q idx : ℕ) : ℕ :=
  if idx ≥ (min q 8 + 1) * 245 then 0 else
  let r := idx % 49
  let kt := idx / 49
  computeGuardFee q (kt / 5) (kt % 5) r

def buildGuardFeeBank (q : ℕ) : NatBank := NatBank.build (guardFeeLeaf q) 12 0 1

def arrivals (h w free : ℕ) : List ℕ :=
  let rates := List.replicate h 1920 ++ List.replicate w 480 ++ List.replicate free 240
  rates.foldl (fun row p =>
    match row with
    | [r0, r1, r2, r3, r4] =>
        let q0 := 79872 - p
        [q0 * r0, p * r0 + q0 * r1, p * r1 + q0 * r2, p * r2 + q0 * r3, p * r3 + 79872 * r4]
    | _ => row) [1, 0, 0, 0, 0]

def guardNumWith (q : ℕ) (gBank : NatBank) (s : Mix.State) (r : ℕ) : ℕ :=
  let n := q - s.k - s.x - s.y - s.h
  let dist := arrivals s.h s.w (n - s.w)
  (List.zipWith (· * ·) dist ((List.range 5).map fun t => gBank.get (guardIdx s.k t r))).sum

def guardDen (q : ℕ) (s : Mix.State) : ℕ :=
  let n := q - s.k - s.x - s.y - s.h
  (1 <<< 204) * 79872 ^ (n + s.h)

def mask60 : ℕ := 0xfffffffffffffff

def unpackEdgeShifts : ℕ → ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ) → ℕ × List (ℕ × ℕ)
  | 0, _, _, _, tot, acc => (tot, acc.reverse)
  | fuel + 1, sIdx, mask, rest, tot, acc =>
      if (mask &&& 1) = 1 then
        let w := rest &&& mask60
        unpackEdgeShifts fuel (sIdx + 1) (mask >>> 1) (rest >>> 60) (tot + w) ((sIdx, w) :: acc)
      else
        unpackEdgeShifts fuel (sIdx + 1) (mask >>> 1) rest tot acc

def unpackCompactEdge (pack : ℕ) : CompactEdge :=
  let a := pack &&& 15
  let b := (pack >>> 4) &&& 15
  let mask := (pack >>> 8) &&& 0x1fffff
  let rest0 := pack >>> 29
  let flatW := if (mask &&& 1) = 1 then rest0 &&& mask60 else 0
  let rest1 := if (mask &&& 1) = 1 then rest0 >>> 60 else rest0
  let ts := unpackEdgeShifts 20 0 (mask >>> 1) rest1 flatW []
  ⟨a, b, ts.1, flatW, ts.2⟩

def parseRankGroup (ps : List ℕ) : List CompactEdge :=
  ps.map unpackCompactEdge

def shapeCompactIdx5 (sh : ℕ) : ℕ :=
  if sh = 0 then 0 else if sh = 1 then 1 else if sh = 2 then 2 else if sh = 4 then 3 else 4

def shapeFromCompactIdx5 (si : ℕ) : ℕ :=
  if si = 0 then 0 else if si = 1 then 1 else if si = 2 then 2 else if si = 3 then 4 else 5

def groupIdx (sh role k m : ℕ) : ℕ := ((shapeCompactIdx5 sh * 3 + role) * 9 + k) * 5 + m

def shapeOf (u j : ℕ) : ℕ :=
  if j = 0 then 0 else if j = 1 then (if u = 16 then 1 else 2) else if j ≤ 7 then 4 else 5

def alphaOf (u j : ℕ) : ℕ × ℕ :=
  if j = 0 then (0, 1)
  else if j ≤ 2 then (u, u - 1)
  else if j = 3 then (2 * (u - 1) + 1, 2 * (u - 1))
  else if j = 4 then (32 * (u - 1) + 1, 32 * (u - 1))
  else (1, 1)

def polyStep (a b : ℕ) (p : List ℕ) : List ℕ :=
  let left := (p ++ [0]).map (a * ·)
  let right := (0 :: p).map (b * ·)
  List.zipWith (· + ·) left right

def polyPow (r a b : ℕ) : List ℕ → List ℕ :=
  Nat.rec id (fun _ ih p => polyStep a b (ih p)) r

def selectionNum (u j n w : ℕ) : List ℕ × ℕ :=
  let ad := alphaOf u j
  (polyPow (n - w) ad.2 ad.1 (polyPow w 1 2 [1]), ad.2 ^ (n - w))

abbrev RawTerm := ℕ × ℕ × ℕ × ℕ × ℕ

def rawOffers (q u : ℕ) (rad : ℕ → ℕ → ℕ → ℕ) (quota : ℕ → List (ℕ × ℕ × ℕ))
    (j : ℕ) (s : Mix.State) : ℕ × List RawTerm :=
  let n := q - s.k - s.x - s.y - s.h
  let selP := selectionNum u j n s.w
  let sel := selP.1
  let selDen := selP.2
  let ad := alphaOf u j
  let aNum := ad.1
  let aDen := ad.2
  let prec := 40 + 12 * (10 - j) + 80
  let init : ℕ × ℕ × List RawTerm := (0, 0, [])
  let res := sel.foldl (fun (st : ℕ × ℕ × List RawTerm) z =>
    let t := st.1
    let dropAcc := st.2.1
    let acc := st.2.2
    if z = 0 then (t + 1, dropAcc, acc)
    else
      let inner := (List.range (s.h + 1)).foldl (fun (da : ℕ × List RawTerm) l =>
        let m := t + l
        let rem := s.h - l
        if s.k + m > 8 ∨ m > 4 ∨ q - n + t > 9 then
          let termDrop := z * Nat.choose s.h l * 4 ^ l * 111 ^ rem *
            100 ^ (s.h - rem) * rad j s.k m
          (da.1 + termDrop, da.2)
        else
          let raw : List (ℕ × ℕ × ℕ) :=
            if t = 1 ∧ l = 0 then
              [(0, (n - s.w) * aNum * 40, aDen * 39), (1, s.w * aNum * 40, aDen * 39)]
            else
              let mult := if l ≥ 2 then 4 ^ l else 1
              [(if l = 1 then 2 else 0, z * Nat.choose s.h l * 40 ^ m * mult, selDen * 39 ^ m)]
          let maxW := min q 9 - s.k - s.x - s.y - m
          let chord : List (ℕ × ℕ × ℕ) :=
            if 3 ≤ j ∧ j ≤ 9 ∧ 0 < rem ∧ rem < maxW then
              [(0, maxW - rem, maxW), (maxW, rem, maxW)]
            else [(rem, 1, 1)]
          let mix : List (ℕ × ℕ × ℕ) :=
            if j = 3 then quota (min q (q - n + s.w + t)) else [(0, 1, 1)]
          let tA' := raw.foldl (fun a1 rw =>
            if rw.2.1 = 0 then a1 else
            chord.foldl (fun a2 ch =>
              if ch.2.1 = 0 then a2 else
              mix.foldl (fun a3 mx =>
                if mx.2.1 = 0 then a3 else
                let wt := ceilDiv ((rw.2.1 * ch.2.1 * mx.2.1) <<< 20) (rw.2.2 * ch.2.2 * mx.2.2)
                (m, rw.1, ch.1, mx.1, wt) :: a3) a2) a1) da.2
          (da.1, tA')) (dropAcc, acc)
      (t + 1, inner.1, inner.2)) init
  let payNum := res.2.1 * 40 ^ n * 111 ^ (2 * (s.x + s.y))
  let payDen := selDen * 100 ^ s.h * 39 ^ n * 100 ^ (2 * (s.x + s.y)) * 2 ^ (244 - prec)
  (ceilDiv payNum payDen, res.2.2.reverse)

def rep144 (n : ℕ) : ℕ := (R144 ^ n - 1) / (R144 - 1)
def panelOnes : ℕ := rep144 48
def panelMask : ℕ := 2 ^ (144 * 48) - 1
def outPanelMask : ℕ := ((1 <<< 76) - 1) * panelOnes
def padLoOnes : ℕ := rep144 4
def padHiOnes : ℕ := rep144 20
def round68 : ℕ := ((1 <<< 68) - 1) * panelOnes

def padPanel (pLo pHi top panel : ℕ) : ℕ :=
  let hi := fieldAt 144 panel 47
  (panel <<< (144 * 4)) + pLo * top + ((pHi * hi) <<< (144 * 52))

def pairLane (tp : ℕ × ℕ) (r : ℕ) : ℕ :=
  if r = 0 then tp.1 else fieldAt 144 tp.2 (r + 3)

def readBankLane (capN : ℕ) (b : PairBank) (s : Mix.State) (r : ℕ) : ℕ :=
  pairLane (b.get (Mix.rank capN s)) r

def buildGuardBank (q capN : ℕ) (sBank gBank : NatBank) (pLo pHi : ℕ) : PairBank :=
  PairBank.build (fun idx =>
    if idx ≥ numStates capN then (0, 0) else
    let s := getState sBank idx
    if !supportedB q 11 s then (0, 0) else
    let den := guardDen q s
    let top := ceilDiv (guardNumWith q gBank s 0) den
    let panel := (List.range 48).foldl (fun acc i =>
      acc + (ceilDiv (guardNumWith q gBank s (i + 1)) den <<< (144 * i))) 0
    (top, padPanel pLo pHi top panel)) (stateBankDepth capN) 0 1

def shiftsAcc (nTop nPad pMask shift : ℕ) : List (ℕ × ℕ) → ℕ × ℕ
  | [] => (0, 0)
  | p :: rest =>
      let r := shiftsAcc nTop nPad pMask shift rest
      (p.2 * nTop + r.1, p.2 * ((nPad >>> (144 * (p.1 + shift))) &&& pMask) + r.2)

def nextStateKXY (k x y m older : ℕ) (e : CompactEdge) : Mix.State :=
  ⟨k + m - e.a - e.b, y + e.b, e.a, x, older⟩

def edgesAcc (capN : ℕ) (nextBank : PairBank) (pOnes pMask : ℕ)
    (k x y m older shift : ℕ) : List CompactEdge → ℕ × ℕ
  | [] => (0, 0)
  | e :: rest =>
      let ns := nextStateKXY k x y m older e
      let r := edgesAcc capN nextBank pOnes pMask k x y m older shift rest
      canonNat (Mix.rank capN ns) fun rnk =>
        let np := nextBank.get rnk
        let sh := shiftsAcc np.1 np.2 pMask shift e.shifts
        ((e.flatW * np.1 + sh.1) + r.1, (e.flatW * np.1 * pOnes + sh.2) + r.2)

def termsAcc (capN : ℕ) (eBank : EdgeBank) (nextBank : PairBank)
    (pOnes pMask sh : ℕ) (s : Mix.State) : List RawTerm → ℕ × ℕ
  | [] => (0, 0)
  | tm :: rest =>
      let r := termsAcc capN eBank nextBank pOnes pMask sh s rest
      canonNat tm.1 fun m =>
      canonNat tm.2.1 fun role =>
      canonNat tm.2.2.1 fun older =>
      canonNat tm.2.2.2.1 fun shift =>
      canonNat (groupIdx sh role s.k m) fun gIdx =>
        let c := edgesAcc capN nextBank pOnes pMask s.k s.x s.y m older shift (eBank.get gIdx)
        (tm.2.2.2.2 * c.1 + r.1, tm.2.2.2.2 * c.2 + r.2)

def stepAcc (q u capN : ℕ) (rad : ℕ → ℕ → ℕ → ℕ) (quota : ℕ → List (ℕ × ℕ × ℕ))
    (eBank : EdgeBank) (pOnes pMask : ℕ) (j : ℕ) (nextBank : PairBank)
    (s : Mix.State) : ℕ × ℕ :=
  let sh := shapeOf u j
  let ro := rawOffers q u rad quota j s
  let t := termsAcc capN eBank nextBank pOnes pMask sh s ro.2
  (ro.1 + t.1, ro.1 * pOnes + t.2)

def contractDepth (capN j : ℕ) : ℕ :=
  if j = 3 then
    if capN ≤ 7 then 14 else 15
  else
    if capN ≤ 8 then 12 else 13

def contractIdx (capN j k x y m role older shift : ℕ) : ℕ :=
  let base := Mix.rank capN ⟨k, x, y, m, older⟩ * 3 + role
  if j = 3 then base * 4 + shift else base

def activeContractCoreB (q capN j k x y m role older : ℕ) : Bool :=
  decide (k ≤ min q 8) && decide (m ≤ 4) && decide (k + m ≤ 8) &&
  decide (k + x + y + m + older ≤ capN) && decide (role < 3) &&
  decide (m ≠ 0 ∨ role = 0) &&
  (if j = 0 then decide (1 ≤ k ∧ x = 0 ∧ y = 0 ∧ m = 0 ∧ role = 0 ∧ older = 0)
   else if j = 1 then decide (older = 0 ∧ role = 0)
   else if j = 2 then decide (role ≠ 1)
   else if 3 ≤ j ∧ j ≤ 9 then decide (older = 0 ∨ older = capN - k - x - y - m)
   else true)

def activeShiftB (shiftMask3 j shift : ℕ) : Bool :=
  if j = 3 then decide (shift < 4) && decide (((shiftMask3 >>> shift) &&& 1) = 1)
  else decide (shift = 0)

def contractLeaf (q u capN shiftMask3 j : ℕ) (sBank : NatBank) (eBank : EdgeBank)
    (pOnes pMask : ℕ) (nextBank : PairBank) (cIdx : ℕ) : ℕ × ℕ :=
  let shift := if j = 3 then cIdx % 4 else 0
  let qr := if j = 3 then cIdx / 4 else cIdx
  let role := qr % 3
  let r5 := qr / 3
  if r5 ≥ numStates capN then (0, 0) else
  let cs := getState sBank r5
  if !(activeContractCoreB q capN j cs.k cs.x cs.y cs.h role cs.w &&
       activeShiftB shiftMask3 j shift) then (0, 0) else
  edgesAcc capN nextBank pOnes pMask cs.k cs.x cs.y cs.h cs.w shift
    (eBank.get (groupIdx (shapeOf u j) role cs.k cs.h))

def buildContractBank (q u capN shiftMask3 j : ℕ) (sBank : NatBank) (eBank : EdgeBank)
    (pOnes pMask : ℕ) (nextBank : PairBank) : PairBank :=
  PairBank.build (contractLeaf q u capN shiftMask3 j sBank eBank pOnes pMask nextBank)
    (contractDepth capN j) 0 1

def termsAccFast (capN j : ℕ) (cBank : PairBank) (s : Mix.State) : List RawTerm → ℕ × ℕ
  | [] => (0, 0)
  | tm :: rest =>
      let r := termsAccFast capN j cBank s rest
      canonNat (contractIdx capN j s.k s.x s.y tm.1 tm.2.1 tm.2.2.1 tm.2.2.2.1) fun cIdx =>
        let c := cBank.get cIdx
        (tm.2.2.2.2 * c.1 + r.1, tm.2.2.2.2 * c.2 + r.2)

def stepAccFast (q u capN : ℕ) (rad : ℕ → ℕ → ℕ → ℕ) (quota : ℕ → List (ℕ × ℕ × ℕ))
    (pOnes : ℕ) (j : ℕ) (cBank : PairBank) (s : Mix.State) : ℕ × ℕ :=
  let ro := rawOffers q u rad quota j s
  let t := termsAccFast capN j cBank s ro.2
  (ro.1 + t.1, ro.1 * pOnes + t.2)

def buildStepBankFast (q u capN shiftMask3 : ℕ)
    (rad : ℕ → ℕ → ℕ → ℕ) (quota : ℕ → List (ℕ × ℕ × ℕ))
    (sBank : NatBank) (eBank : EdgeBank)
    (pOnes pMask outMask rnd68 pLo pHi : ℕ) (j : ℕ) (nextBank : PairBank) : PairBank :=
  let cBank := buildContractBank q u capN shiftMask3 j sBank eBank pOnes pMask nextBank
  PairBank.build (fun idx =>
    if idx ≥ numStates capN then (0, 0) else
    let s := getState sBank idx
    if !supportedB q j s then (0, 0) else
    let ap := stepAccFast q u capN rad quota pOnes j cBank s
    let outTop := (ap.1 + (1 <<< 68) - 1) >>> 68
    let outPanel := ((ap.2 + rnd68) >>> 68) &&& outMask
    (outTop, padPanel pLo pHi outTop outPanel)) (stateBankDepth capN) 0 1

def checkRange (lo hi : ℕ) (p : ℕ → Bool) : Bool :=
  (List.range (hi - lo)).all fun d => p (lo + d)

theorem checkRange_join {a b c : ℕ} {p : ℕ → Bool} (hab : a ≤ b) (hbc : b ≤ c)
    (h1 : checkRange a b p = true) (h2 : checkRange b c p = true) :
    checkRange a c p = true := by
  simp only [checkRange, List.all_eq_true, List.mem_range] at h1 h2 ⊢
  intro d hd
  by_cases hlt : a + d < b
  · exact h1 d (by omega)
  · have h2' := h2 (a + d - b) (by omega)
    rwa [show b + (a + d - b) = a + d by omega] at h2'

theorem checkRange_zero {n : ℕ} {p : ℕ → Bool} (h : checkRange 0 n p = true)
    {r : ℕ} (hr : r < n) : p r = true := by
  unfold checkRange at h
  rw [List.all_eq_true] at h
  have hr' : r ∈ List.range (n - 0) := List.mem_range.mpr (by omega)
  simpa only [Nat.zero_add] using h r hr'

theorem checkRange_of_forall {n : ℕ} {p : ℕ → Bool} (h : ∀ r < n, p r = true) :
    checkRange 0 n p = true := by
  unfold checkRange
  rw [List.all_eq_true]
  intro r hr
  have hrlt : r < n := by have := List.mem_range.mp hr; omega
  simpa only [Nat.zero_add] using h r hrlt

def checkWellFormedAt (q : ℕ) (sBank : NatBank) (j : ℕ) (b : PairBank) (rnk : ℕ) : Bool :=
  let s := getState sBank rnk
  if supportedB q j s then
    let tp := b.get rnk
    decide (tp.1 < R144) &&
    (List.range 48).all (fun i =>
      decide (pairLane tp (i + 1) ≤ pairLane tp i)) &&
    (List.range 72).all (fun k =>
      decide (fieldAt 144 tp.2 k =
        pairLane tp (if k < 4 then 0 else min 48 (k - 3))))
  else true

def checkGuardAt (q : ℕ) (sBank gBank : NatBank) (b11 : PairBank) (rnk : ℕ) : Bool :=
  let s := getState sBank rnk
  if supportedB q 11 s then
    let den := guardDen q s
    let tp := b11.get rnk
    (List.range 49).all fun r =>
      decide (guardNumWith q gBank s r ≤ pairLane tp r * den)
  else true

def checkStepAt (q u capN : ℕ) (rad : ℕ → ℕ → ℕ → ℕ) (quota : ℕ → List (ℕ × ℕ × ℕ))
    (sBank : NatBank) (eBank : EdgeBank) (pOnes pMask : ℕ)
    (j : ℕ) (cur next : PairBank) (rnk : ℕ) : Bool :=
  let s := getState sBank rnk
  if supportedB q j s then
    let sh := shapeOf u j
    let ro := rawOffers q u rad quota j s
    let wtOk := ro.2.all fun tm =>
      decide (tm.2.2.2.1 ≤ 4) &&
      (eBank.get (groupIdx sh tm.2.1 s.k tm.1)).all fun e =>
        supportedB q (j + 1) (nextStateKXY s.k s.x s.y tm.1 tm.2.2.1 e) &&
        e.shifts.all fun p => decide (p.1 < 20)
    let ap := stepAcc q u capN rad quota eBank pOnes pMask j next s
    let tp := cur.get rnk
    wtOk && decide (ap.1 < R144) &&
    decide (ap.1 ≤ 2 ^ 68 * pairLane tp 0) &&
    (List.range 48).all fun i =>
      decide (fieldAt 144 ap.2 i ≤ 2 ^ 68 * pairLane tp (i + 1))
  else true

def checkContractMeta (q u capN j : ℕ) (sBank : NatBank) (eBank : EdgeBank) (qr : ℕ) : Bool :=
  let role := qr % 3
  let r5 := qr / 3
  if r5 ≥ numStates capN then true else
  let cs := getState sBank r5
  if activeContractCoreB q capN j cs.k cs.x cs.y cs.h role cs.w then
    (eBank.get (groupIdx (shapeOf u j) role cs.k cs.h)).all fun e =>
      supportedB q (j + 1) (nextStateKXY cs.k cs.x cs.y cs.h cs.w e) &&
      e.shifts.all fun p => decide (p.1 < 20)
  else true

def checkTermFastOk (q capN shiftMask3 j : ℕ) (s : Mix.State) (tm : RawTerm) : Bool :=
  activeContractCoreB q capN j s.k s.x s.y tm.1 tm.2.1 tm.2.2.1 &&
  activeShiftB shiftMask3 j tm.2.2.2.1 &&
  decide (contractIdx capN j s.k s.x s.y tm.1 tm.2.1 tm.2.2.1 tm.2.2.2.1 <
    2 ^ contractDepth capN j)

def checkStepFast (q u capN shiftMask3 : ℕ)
    (rad : ℕ → ℕ → ℕ → ℕ) (quota : ℕ → List (ℕ × ℕ × ℕ))
    (sBank : NatBank) (pOnes : ℕ) (j : ℕ) (cBank cur : PairBank) (rnk : ℕ) : Bool :=
  let s := getState sBank rnk
  if supportedB q j s then
    let ro := rawOffers q u rad quota j s
    let wtOk := ro.2.all (checkTermFastOk q capN shiftMask3 j s)
    let ap := stepAccFast q u capN rad quota pOnes j cBank s
    let tp := cur.get rnk
    wtOk && decide (ap.1 < R144) &&
    decide (ap.1 ≤ 2 ^ 68 * pairLane tp 0) &&
    (List.range 48).all fun i =>
      decide (fieldAt 144 ap.2 i ≤ 2 ^ 68 * pairLane tp (i + 1))
  else true

theorem activeContractCoreB_bounds {q capN j k x y m role older : ℕ}
    (h : activeContractCoreB q capN j k x y m role older = true) :
    Mix.count ⟨k, x, y, m, older⟩ ≤ capN ∧ role < 3 := by
  unfold activeContractCoreB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have h4 : k + x + y + m + older ≤ capN := h.1.1.1.2
  have h5 : role < 3 := h.1.1.2
  exact ⟨h4, h5⟩

theorem activeShiftB_bounds {shiftMask3 j shift : ℕ}
    (h : activeShiftB shiftMask3 j shift = true) :
    (if j = 3 then shift < 4 else shift = 0) ∧ shift ≤ 4 := by
  unfold activeShiftB at h
  by_cases hj3 : j = 3
  · rw [if_pos hj3] at h ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, by omega⟩
  · rw [if_neg hj3] at h ⊢
    simp only [decide_eq_true_eq] at h
    exact ⟨h, by omega⟩

theorem contractIdx_invert (capN j k x y m role older shift : ℕ)
    (hrole : role < 3) (hsh : if j = 3 then shift < 4 else shift = 0) :
    let cIdx := contractIdx capN j k x y m role older shift
    let r5 := Mix.rank capN ⟨k, x, y, m, older⟩
    (if j = 3 then cIdx % 4 else 0) = shift ∧
    (if j = 3 then cIdx / 4 else cIdx) = r5 * 3 + role ∧
    (r5 * 3 + role) % 3 = role ∧
    (r5 * 3 + role) / 3 = r5 := by
  dsimp only [contractIdx]
  set r5 := Mix.rank capN ⟨k, x, y, m, older⟩
  by_cases hj3 : j = 3
  · simp only [if_pos hj3] at hsh ⊢
    refine ⟨by omega, by omega, by omega, by omega⟩
  · simp only [if_neg hj3] at hsh ⊢
    refine ⟨hsh.symm, trivial, by omega, by omega⟩

theorem contractLeaf_eq_edgesAcc (q u capN shiftMask3 j : ℕ)
    (sBank : NatBank) (eBank : EdgeBank) (pOnes pMask : ℕ) (nextBank : PairBank)
    (hinv : checkRankInv capN sBank = true)
    (k x y m role older shift : ℕ)
    (hact : activeContractCoreB q capN j k x y m role older = true)
    (hshB : activeShiftB shiftMask3 j shift = true) :
    contractLeaf q u capN shiftMask3 j sBank eBank pOnes pMask nextBank
        (contractIdx capN j k x y m role older shift) =
      edgesAcc capN nextBank pOnes pMask k x y m older shift
        (eBank.get (groupIdx (shapeOf u j) role k m)) := by
  obtain ⟨hcnt, hrole⟩ := activeContractCoreB_bounds hact
  obtain ⟨hsh, _⟩ := activeShiftB_bounds hshB
  obtain ⟨hr5_lt, hs_eq⟩ := rank_state_inv hinv hcnt
  obtain ⟨e1, e2, e3, e4⟩ := contractIdx_invert capN j k x y m role older shift hrole hsh
  unfold contractLeaf
  dsimp only
  rw [e1, e2, e3, e4]
  have hnge : ¬ (Mix.rank capN ⟨k, x, y, m, older⟩ ≥ numStates capN) := by omega
  rw [if_neg hnge, hs_eq]
  dsimp only
  have hnot : (!(activeContractCoreB q capN j k x y m role older &&
      activeShiftB shiftMask3 j shift)) = false := by
    rw [hact, hshB]; rfl
  rw [hnot]
  rfl

theorem checkContractMeta_at (q u capN j : ℕ) (sBank : NatBank) (eBank : EdgeBank)
    (hinv : checkRankInv capN sBank = true)
    (hcMeta : checkRange 0 (3 * numStates capN) (checkContractMeta q u capN j sBank eBank) = true)
    (k x y m role older : ℕ)
    (hact : activeContractCoreB q capN j k x y m role older = true) :
    ((eBank.get (groupIdx (shapeOf u j) role k m)).all fun e =>
      supportedB q (j + 1) (nextStateKXY k x y m older e) &&
      e.shifts.all fun p => decide (p.1 < 20)) = true := by
  obtain ⟨hcnt, hrole⟩ := activeContractCoreB_bounds hact
  obtain ⟨hr5_lt, hs_eq⟩ := rank_state_inv hinv hcnt
  set r5 := Mix.rank capN ⟨k, x, y, m, older⟩
  have hqr_lt : r5 * 3 + role < 3 * numStates capN := by omega
  have h := checkRange_zero hcMeta hqr_lt
  unfold checkContractMeta at h
  dsimp only at h
  have e3 : (r5 * 3 + role) % 3 = role := by omega
  have e4 : (r5 * 3 + role) / 3 = r5 := by omega
  have hnge : ¬ (r5 ≥ numStates capN) := by omega
  rw [e3, e4, if_neg hnge, hs_eq] at h
  dsimp only at h
  rw [if_pos hact] at h
  exact h

theorem termsAccFast_eq_termsAcc (q u capN shiftMask3 j : ℕ)
    (sBank : NatBank) (eBank : EdgeBank) (pOnes pMask : ℕ)
    (cBank nextBank : PairBank)
    (hinv : checkRankInv capN sBank = true)
    (hcBank : cBank = buildContractBank q u capN shiftMask3 j sBank eBank pOnes pMask nextBank)
    (s : Mix.State) (tms : List RawTerm)
    (hok : tms.all (checkTermFastOk q capN shiftMask3 j s) = true) :
    termsAccFast capN j cBank s tms =
      termsAcc capN eBank nextBank pOnes pMask (shapeOf u j) s tms := by
  induction tms with
  | nil => rfl
  | cons tm rest ih =>
      rw [List.all_cons, Bool.and_eq_true] at hok
      obtain ⟨htm, hrest⟩ := hok
      unfold checkTermFastOk at htm
      simp only [Bool.and_eq_true, decide_eq_true_eq] at htm
      obtain ⟨⟨hact, hshB⟩, hidx_lt⟩ := htm
      simp only [termsAccFast, termsAcc, canonNat_eq, ih hrest]
      have hget : cBank.get (contractIdx capN j s.k s.x s.y tm.1 tm.2.1 tm.2.2.1 tm.2.2.2.1) =
          edgesAcc capN nextBank pOnes pMask s.k s.x s.y tm.1 tm.2.2.1 tm.2.2.2.1
            (eBank.get (groupIdx (shapeOf u j) tm.2.1 s.k tm.1)) := by
        rw [hcBank, buildContractBank, PairBank.build_get _ _ 0 1 _ hidx_lt,
          Nat.zero_add, Nat.mul_one]
        exact contractLeaf_eq_edgesAcc q u capN shiftMask3 j sBank eBank pOnes pMask
          nextBank hinv s.k s.x s.y tm.1 tm.2.1 tm.2.2.1 tm.2.2.2.1 hact hshB
      rw [hget]

theorem checkStepFast_to_checkStep (q u capN shiftMask3 : ℕ)
    (rad : ℕ → ℕ → ℕ → ℕ) (quota : ℕ → List (ℕ × ℕ × ℕ))
    (sBank : NatBank) (eBank : EdgeBank) (j : ℕ) (cBank cur next : PairBank)
    (hinv : checkRankInv capN sBank = true)
    (hcBank : cBank = buildContractBank q u capN shiftMask3 j sBank eBank panelOnes panelMask next)
    (hcMeta : checkRange 0 (3 * numStates capN) (checkContractMeta q u capN j sBank eBank) = true)
    (hfast : checkRange 0 (numStates capN)
      (checkStepFast q u capN shiftMask3 rad quota sBank panelOnes j cBank cur) = true) :
    checkRange 0 (numStates capN)
      (checkStepAt q u capN rad quota sBank eBank panelOnes panelMask j cur next) = true := by
  refine checkRange_of_forall fun rnk hrnk => ?_
  have hf := checkRange_zero hfast hrnk
  unfold checkStepFast at hf
  unfold checkStepAt
  dsimp only at hf ⊢
  by_cases hsb : supportedB q j (getState sBank rnk) = true
  · rw [if_pos hsb] at hf ⊢
    have hwt_fast : ((rawOffers q u rad quota j (getState sBank rnk)).2.all
        (checkTermFastOk q capN shiftMask3 j (getState sBank rnk))) = true := by
      simp only [Bool.and_eq_true] at hf
      exact hf.1.1.1
    have hap_eq : stepAccFast q u capN rad quota panelOnes j cBank (getState sBank rnk) =
        stepAcc q u capN rad quota eBank panelOnes panelMask j next (getState sBank rnk) := by
      let ro := rawOffers q u rad quota j (getState sBank rnk)
      have hterms : termsAccFast capN j cBank (getState sBank rnk) ro.2 =
          termsAcc capN eBank next panelOnes panelMask (shapeOf u j) (getState sBank rnk) ro.2 :=
        termsAccFast_eq_termsAcc q u capN shiftMask3 j sBank eBank panelOnes panelMask
          cBank next hinv hcBank _ _ hwt_fast
      show (ro.1 + (termsAccFast capN j cBank (getState sBank rnk) ro.2).1,
            ro.1 * panelOnes + (termsAccFast capN j cBank (getState sBank rnk) ro.2).2) =
           (ro.1 + (termsAcc capN eBank next panelOnes panelMask (shapeOf u j) (getState sBank rnk) ro.2).1,
            ro.1 * panelOnes + (termsAcc capN eBank next panelOnes panelMask (shapeOf u j) (getState sBank rnk) ro.2).2)
      rw [hterms]
    rw [hap_eq] at hf
    simp only [Bool.and_eq_true] at hf ⊢
    refine ⟨⟨⟨?_, hf.1.1.2⟩, hf.1.2⟩, hf.2⟩
    rw [List.all_eq_true] at hwt_fast ⊢
    intro tm htm
    have htm_ok := hwt_fast tm htm
    unfold checkTermFastOk at htm_ok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at htm_ok
    obtain ⟨⟨hact, hshB⟩, _⟩ := htm_ok
    obtain ⟨_, hsh4⟩ := activeShiftB_bounds hshB
    rw [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hsh4, checkContractMeta_at q u capN j sBank eBank hinv hcMeta
      (getState sBank rnk).k (getState sBank rnk).x (getState sBank rnk).y
      tm.1 tm.2.1 tm.2.2.1 hact⟩
  · have hnsb : supportedB q j (getState sBank rnk) = false :=
      Bool.eq_false_iff.mpr hsb
    rw [hnsb]; rfl

/-! ### Polymorphic Symbolic Bridge to `Receipt q V O G` and `CellTableC` -/

open scoped Classical
noncomputable section

def edgeShiftSum : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | p :: rest, ν => (if p.1 = ν then p.2 else 0) + edgeShiftSum rest ν

def edgeVec (e : CompactEdge) : ℕ → ℚ
  | 0 => (e.flatW : ℚ)
  | ν + 1 => (edgeShiftSum e.shifts ν : ℚ)

theorem edgeVec_nonneg (e : CompactEdge) (ν : ℕ) : 0 ≤ edgeVec e ν := by
  cases ν <;> exact Nat.cast_nonneg _

def vNatOf (q capN : ℕ) (bankAt : ℕ → PairBank) (j : ℕ) (s : Mix.State) (r : ℕ) : ℕ :=
  if decide (j ≤ 11) && supportedB q j s && decide (r ≤ 48) then
    readBankLane capN (bankAt j) s r
  else 0

def pageOf (q capN : ℕ) (bankAt : ℕ → PairBank) : ChainDetailed.Page :=
  fun j s r => (vNatOf q capN bankAt j s r : ℚ)

def mkItemOf (eBank : EdgeBank) (sh : ℕ) (s : Mix.State) (tm : RawTerm) : Item where
  wt := (tm.2.2.2.2 : ℚ)
  shift := tm.2.2.2.1
  succ := (eBank.get (groupIdx sh tm.2.1 s.k tm.1)).map fun e =>
    (nextStateKXY s.k s.x s.y tm.1 tm.2.2.1 e, edgeVec e)

def offersOf (q u : ℕ) (rad : ℕ → ℕ → ℕ → ℕ) (quota : ℕ → List (ℕ × ℕ × ℕ))
    (eBank : EdgeBank) : Offers where
  payment j s := ((rawOffers q u rad quota j s).1 : ℚ)
  items j s := (rawOffers q u rad quota j s).2.map (mkItemOf eBank (shapeOf u j) s)

def guardOf (q : ℕ) (gBank : NatBank) (s : Mix.State) (r : ℕ) : ℚ :=
  (guardNumWith q gBank s r : ℚ) / (guardDen q s : ℚ)

theorem pageOf_eq_lane (q capN : ℕ) (bankAt : ℕ → PairBank)
    {j : ℕ} (hj : j ≤ 11) {s : Mix.State} (hs : Supported q j s) {r : ℕ} (hr : r ≤ 48) :
    pageOf q capN bankAt j s r = (readBankLane capN (bankAt j) s r : ℚ) := by
  unfold pageOf vNatOf
  have hsb : supportedB q j s = true := (supportedB_iff q j s).mpr hs
  simp [hj, hsb, hr]

theorem bank_wellFormed {q capN : ℕ} {sBank : NatBank} {bankAt : ℕ → PairBank}
    (hcap : capN = min q 9) (hinv : checkRankInv capN sBank = true)
    (hwf : ∀ j ≤ 11, checkRange 0 (numStates capN)
      (checkWellFormedAt q sBank j (bankAt j)) = true)
    {j : ℕ} (hj : j ≤ 11) {s : Mix.State} (hs : Supported q j s) :
    ((bankAt j).get (Mix.rank capN s)).1 < R144 ∧
    (∀ r < 48, readBankLane capN (bankAt j) s (r + 1) ≤
      readBankLane capN (bankAt j) s r) ∧
    (∀ k < 72, _root_.Alias29.Radix.unpack R144
      ((bankAt j).get (Mix.rank capN s)).2 k =
      readBankLane capN (bankAt j) s (if k < 4 then 0 else min 48 (k - 3))) := by
  have hcnt : Mix.count s ≤ capN := hcap ▸ hs.count_le
  obtain ⟨hrlt, hsinv⟩ := rank_state_inv hinv hcnt
  have hsb : supportedB q j s = true := (supportedB_iff q j s).mpr hs
  have h := checkRange_zero (hwf j hj) hrlt
  unfold checkWellFormedAt at h
  dsimp only at h
  rw [hsinv, if_pos hsb] at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  refine ⟨h.1.1, h.1.2, ?_⟩
  intro k hk
  rw [← fieldAt_eq 144]
  exact h.2 k hk

theorem readBankLane_le_zero (capN : ℕ) (b : PairBank) (s : Mix.State)
    (hanti : ∀ r < 48, readBankLane capN b s (r + 1) ≤ readBankLane capN b s r) :
    ∀ r ≤ 48, readBankLane capN b s r ≤ (b.get (Mix.rank capN s)).1 := by
  have h0 : readBankLane capN b s 0 = (b.get (Mix.rank capN s)).1 := by
    simp [readBankLane, pairLane]
  intro r hr
  rw [← h0]
  induction r with
  | zero => exact le_rfl
  | succ r ih => exact (hanti r (by omega)).trans (ih (by omega))

theorem rep144_eq_encode (n : ℕ) :
    rep144 n = _root_.Alias29.Radix.encode R144 n (fun _ => 1) := by
  have e : (R144 - 1) * _root_.Alias29.Radix.encode R144 n (fun _ => 1) + 1 = R144 ^ n := by
    induction n with
    | zero => simp [_root_.Alias29.Radix.encode]
    | succ n ih =>
        unfold _root_.Alias29.Radix.encode at *
        rw [sum_range_succ, mul_add, one_mul, pow_succ, add_right_comm, ih]
        have h1 : 1 ≤ R144 := by unfold R144; decide
        calc R144 ^ n + (R144 - 1) * R144 ^ n
            = ((R144 - 1) + 1) * R144 ^ n := by ring
          _ = R144 * R144 ^ n := by rw [Nat.sub_add_cancel h1]
          _ = R144 ^ n * R144 := by ring
  unfold rep144
  have hpos : 0 < R144 - 1 := by unfold R144; decide
  rw [← e, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ hpos]

theorem unpack_mul_panelOnes (x i : ℕ) (hx : x < R144) (hi : i < 48) :
    _root_.Alias29.Radix.unpack R144 (x * panelOnes) i = x := by
  unfold panelOnes
  rw [rep144_eq_encode]
  have he : x * _root_.Alias29.Radix.encode R144 48 (fun _ => 1) =
      _root_.Alias29.Radix.encode R144 48 (fun _ => x) := by
    unfold _root_.Alias29.Radix.encode
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [he]
  exact _root_.Alias29.Radix.extract R144 (by unfold R144; decide) 48
    (fun _ => x) (fun _ _ => hx) i hi

theorem panelMask_eq_mod (x : ℕ) : x &&& panelMask = x % (R144 ^ 48) := by
  unfold panelMask
  have hp : 2 ^ (144 * 48) = R144 ^ 48 := by unfold R144; rw [← pow_mul]
  rw [Nat.and_two_pow_sub_one_eq_mod, hp]

theorem unpack_shift_mask (pad offset i : ℕ) (hi : i < 48) :
    _root_.Alias29.Radix.unpack R144 ((pad >>> (144 * offset)) &&& panelMask) i =
      _root_.Alias29.Radix.unpack R144 pad (offset + i) := by
  rw [panelMask_eq_mod, _root_.Alias29.Radix.clipEntry R144 _ 48 i hi]
  exact _root_.Alias29.Radix.shiftEntry 144 pad i offset

theorem pad_idx_eq_cl (offset i : ℕ) :
    (if offset + i < 4 then 0 else min 48 (offset + i - 3)) =
      cl (i + 1) ((offset : ℤ) - 4) := by
  unfold cl
  rw [if_neg (Nat.succ_ne_zero i)]
  by_cases h : offset + i < 4
  · rw [if_pos h]; omega
  · rw [if_neg h]; omega

theorem unpack_add_bounded {t₁ p₁ t₂ p₂ : ℕ} {f₁ f₂ : ℕ → ℕ}
    (h₁ : ∀ i < 48, _root_.Alias29.Radix.unpack R144 p₁ i = f₁ i ∧ f₁ i ≤ t₁)
    (h₂ : ∀ i < 48, _root_.Alias29.Radix.unpack R144 p₂ i = f₂ i ∧ f₂ i ≤ t₂)
    (hlt : t₁ + t₂ < R144) :
    ∀ i < 48,
      _root_.Alias29.Radix.unpack R144 (p₁ + p₂) i = f₁ i + f₂ i ∧
      f₁ i + f₂ i ≤ t₁ + t₂ := by
  intro i hi
  refine ⟨?_, Nat.add_le_add (h₁ i hi).2 (h₂ i hi).2⟩
  rw [_root_.Alias29.Radix.addAt R144 p₁ p₂ i]
  · rw [(h₁ i hi).1, (h₂ i hi).1]
  · intro j hj
    have hj48 : j < 48 := lt_of_le_of_lt hj hi
    rw [(h₁ j hj48).1, (h₂ j hj48).1]
    exact lt_of_le_of_lt (Nat.add_le_add (h₁ j hj48).2 (h₂ j hj48).2) hlt

theorem unpack_scale_bounded (c : ℕ) {t p : ℕ} {f : ℕ → ℕ}
    (h : ∀ i < 48, _root_.Alias29.Radix.unpack R144 p i = f i ∧ f i ≤ t)
    (hlt : c * t < R144) :
    ∀ i < 48,
      _root_.Alias29.Radix.unpack R144 (c * p) i = c * f i ∧
      c * f i ≤ c * t := by
  intro i hi
  refine ⟨?_, Nat.mul_le_mul_left c (h i hi).2⟩
  rw [_root_.Alias29.Radix.scaleAt R144 c p i]
  · rw [(h i hi).1]
  · intro j hj
    have hj48 : j < 48 := lt_of_le_of_lt hj hi
    rw [(h j hj48).1]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left c (h j hj48).2) hlt

theorem unpack_const_bounded (c : ℕ) (hlt : c < R144) :
    ∀ i < 48,
      _root_.Alias29.Radix.unpack R144 (c * panelOnes) i = c ∧ c ≤ c :=
  fun i hi => ⟨unpack_mul_panelOnes c i hlt hi, le_rfl⟩

theorem sum_edgeShiftSum (shifts : List (ℕ × ℕ))
    (h : ∀ p ∈ shifts, p.1 < 20) (g : ℕ → ℕ) :
    (∑ ν ∈ range 20, edgeShiftSum shifts ν * g ν) =
      (shifts.map fun p => p.2 * g p.1).sum := by
  induction shifts with
  | nil => simp [edgeShiftSum]
  | cons p rest ih =>
      have hs : p.1 ∈ range 20 := mem_range.mpr (h p (List.mem_cons.mpr (Or.inl rfl)))
      have hrest : ∀ q0 ∈ rest, q0.1 < 20 := fun q0 hq => h q0 (List.mem_cons.mpr (Or.inr hq))
      simp only [edgeShiftSum, add_mul, sum_add_distrib, ite_mul, zero_mul,
        ih hrest, List.map_cons, List.sum_cons]
      congr 1
      rw [← sum_erase_add _ _ hs]
      have hz : ∑ x ∈ (range 20).erase p.1, (if p.1 = x then p.2 * g x else 0) = 0 := by
        refine sum_eq_zero fun x hx => ?_
        have hne : p.1 ≠ x := (mem_erase.mp hx).1.symm
        rw [if_neg hne]
      rw [hz, zero_add, if_pos rfl]

def shiftsLaneSum (capN : ℕ) (b : PairBank) (ns : Mix.State) (r shift : ℕ) :
    List (ℕ × ℕ) → ℕ
  | [] => 0
  | p :: rest =>
      p.2 * readBankLane capN b ns (cl r (((p.1 : ℤ) + 1) - 5 + (shift : ℤ))) +
        shiftsLaneSum capN b ns r shift rest

theorem shiftsLaneSum_eq_map (capN : ℕ) (b : PairBank) (ns : Mix.State) (r shift : ℕ)
    (shifts : List (ℕ × ℕ)) :
    shiftsLaneSum capN b ns r shift shifts =
      (shifts.map fun p =>
        p.2 * readBankLane capN b ns (cl r (((p.1 : ℤ) + 1) - 5 + (shift : ℤ)))).sum := by
  induction shifts with
  | nil => rfl
  | cons p rest ih => simp only [shiftsLaneSum, List.map_cons, List.sum_cons, ih]

theorem shiftsLaneSum_zero (capN : ℕ) (b : PairBank) (ns : Mix.State) (shift : ℕ)
    (shifts : List (ℕ × ℕ)) :
    shiftsLaneSum capN b ns 0 shift shifts =
      (shiftsAcc (b.get (Mix.rank capN ns)).1 (b.get (Mix.rank capN ns)).2
        panelMask shift shifts).1 := by
  have h0 : readBankLane capN b ns 0 = (b.get (Mix.rank capN ns)).1 := by
    simp [readBankLane, pairLane]
  induction shifts with
  | nil => rfl
  | cons p rest ih => simp only [shiftsLaneSum, shiftsAcc, cl_zero, h0, ih]

theorem shiftsAcc_unpack (capN : ℕ) (b : PairBank) (ns : Mix.State)
    (hanti : ∀ r ≤ 48, readBankLane capN b ns r ≤ (b.get (Mix.rank capN ns)).1)
    (hpad : ∀ k < 72, _root_.Alias29.Radix.unpack R144 (b.get (Mix.rank capN ns)).2 k =
      readBankLane capN b ns (if k < 4 then 0 else min 48 (k - 3)))
    (shift : ℕ) (hshift : shift ≤ 4) (shifts : List (ℕ × ℕ))
    (hidx : ∀ p ∈ shifts, p.1 < 20)
    (htop : (shiftsAcc (b.get (Mix.rank capN ns)).1 (b.get (Mix.rank capN ns)).2
      panelMask shift shifts).1 < R144) :
    ∀ i < 48,
      _root_.Alias29.Radix.unpack R144
        (shiftsAcc (b.get (Mix.rank capN ns)).1 (b.get (Mix.rank capN ns)).2
          panelMask shift shifts).2 i =
        shiftsLaneSum capN b ns (i + 1) shift shifts ∧
      shiftsLaneSum capN b ns (i + 1) shift shifts ≤
        (shiftsAcc (b.get (Mix.rank capN ns)).1 (b.get (Mix.rank capN ns)).2
          panelMask shift shifts).1 := by
  induction shifts with
  | nil =>
      intro i _
      rw [_root_.Alias29.Radix.field]
      simp [shiftsAcc, shiftsLaneSum]
  | cons p rest ih =>
      simp only [shiftsAcc, shiftsLaneSum] at htop ⊢
      have hp20 : p.1 < 20 := hidx p (List.mem_cons.mpr (Or.inl rfl))
      have hrest : ∀ q0 ∈ rest, q0.1 < 20 := fun q0 hq => hidx q0 (List.mem_cons.mpr (Or.inr hq))
      have hhead :
          ∀ i < 48,
            _root_.Alias29.Radix.unpack R144
              (((b.get (Mix.rank capN ns)).2 >>> (144 * (p.1 + shift))) &&& panelMask) i =
              readBankLane capN b ns (cl (i + 1) (((p.1 : ℤ) + 1) - 5 + (shift : ℤ))) ∧
            readBankLane capN b ns (cl (i + 1) (((p.1 : ℤ) + 1) - 5 + (shift : ℤ))) ≤
              (b.get (Mix.rank capN ns)).1 := by
        intro i hi
        refine ⟨?_, hanti _ (cl_le _ _)⟩
        rw [unpack_shift_mask _ (p.1 + shift) i hi, hpad (p.1 + shift + i) (by omega),
          pad_idx_eq_cl (p.1 + shift) i]
        have hz : (((p.1 + shift : ℕ) : ℤ) - 4) = ((p.1 : ℤ) + 1) - 5 + (shift : ℤ) := by
          push_cast; ring
        rw [hz]
      exact unpack_add_bounded
        (unpack_scale_bounded p.2 hhead (by omega))
        (ih hrest (by omega)) htop

def edgesLaneSum (capN : ℕ) (b : PairBank) (s : Mix.State) (m older r shift : ℕ) :
    List CompactEdge → ℕ
  | [] => 0
  | e :: rest =>
      let ns := nextStateKXY s.k s.x s.y m older e
      (e.flatW * readBankLane capN b ns 0 + shiftsLaneSum capN b ns r shift e.shifts) +
        edgesLaneSum capN b s m older r shift rest

theorem edgesLaneSum_zero (capN : ℕ) (b : PairBank) (s : Mix.State) (m older shift : ℕ)
    (es : List CompactEdge) :
    edgesLaneSum capN b s m older 0 shift es =
      (edgesAcc capN b panelOnes panelMask s.k s.x s.y m older shift es).1 := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
      have h0 : readBankLane capN b (nextStateKXY s.k s.x s.y m older e) 0 =
          (b.get (Mix.rank capN (nextStateKXY s.k s.x s.y m older e))).1 := by
        simp [readBankLane, pairLane]
      simp only [edgesLaneSum, edgesAcc, canonNat_eq, h0, shiftsLaneSum_zero, ih]

theorem edgesAcc_unpack {q capN : ℕ} {sBank : NatBank} {bankAt : ℕ → PairBank}
    (hcap : capN = min q 9) (hinv : checkRankInv capN sBank = true)
    (hwf : ∀ j ≤ 11, checkRange 0 (numStates capN)
      (checkWellFormedAt q sBank j (bankAt j)) = true)
    {j : ℕ} (hj : j < 11) (s : Mix.State) (m older shift : ℕ)
    (hshift : shift ≤ 4) (es : List CompactEdge)
    (hes : ∀ e ∈ es, Supported q (j + 1) (nextStateKXY s.k s.x s.y m older e) ∧
      ∀ p ∈ e.shifts, p.1 < 20)
    (htop : (edgesAcc capN (bankAt (j + 1)) panelOnes panelMask
      s.k s.x s.y m older shift es).1 < R144) :
    ∀ i < 48,
      _root_.Alias29.Radix.unpack R144
        (edgesAcc capN (bankAt (j + 1)) panelOnes panelMask
          s.k s.x s.y m older shift es).2 i =
        edgesLaneSum capN (bankAt (j + 1)) s m older (i + 1) shift es ∧
      edgesLaneSum capN (bankAt (j + 1)) s m older (i + 1) shift es ≤
        (edgesAcc capN (bankAt (j + 1)) panelOnes panelMask
          s.k s.x s.y m older shift es).1 := by
  induction es with
  | nil =>
      intro i _
      rw [_root_.Alias29.Radix.field]
      simp [edgesAcc, edgesLaneSum]
  | cons e rest ih =>
      simp only [edgesAcc, edgesLaneSum, canonNat_eq] at htop ⊢
      have he := hes e (List.mem_cons.mpr (Or.inl rfl))
      have hrest := fun e' he' => hes e' (List.mem_cons.mpr (Or.inr he'))
      have wf := bank_wellFormed hcap hinv hwf (by omega : j + 1 ≤ 11) he.1
      have h0 : readBankLane capN (bankAt (j + 1)) (nextStateKXY s.k s.x s.y m older e) 0 =
          ((bankAt (j + 1)).get (Mix.rank capN (nextStateKXY s.k s.x s.y m older e))).1 := by
        simp [readBankLane, pairLane]
      rw [h0]
      exact unpack_add_bounded
        (unpack_add_bounded
          (unpack_const_bounded _ (by omega))
          (shiftsAcc_unpack capN _ _ (readBankLane_le_zero capN _ _ wf.2.1)
            wf.2.2 shift hshift e.shifts he.2 (by omega))
          (by omega))
        (ih hrest (by omega)) htop

def termsLaneSum (capN : ℕ) (eBank : EdgeBank) (b : PairBank)
    (sh : ℕ) (s : Mix.State) (r : ℕ) : List RawTerm → ℕ
  | [] => 0
  | tm :: rest =>
      tm.2.2.2.2 * edgesLaneSum capN b s tm.1 tm.2.2.1 r tm.2.2.2.1
        (eBank.get (groupIdx sh tm.2.1 s.k tm.1)) +
      termsLaneSum capN eBank b sh s r rest

theorem termsLaneSum_zero (capN : ℕ) (eBank : EdgeBank) (b : PairBank)
    (sh : ℕ) (s : Mix.State) (tms : List RawTerm) :
    termsLaneSum capN eBank b sh s 0 tms =
      (termsAcc capN eBank b panelOnes panelMask sh s tms).1 := by
  induction tms with
  | nil => rfl
  | cons tm rest ih => simp only [termsLaneSum, termsAcc, canonNat_eq, edgesLaneSum_zero, ih]

theorem termsAcc_unpack {q capN : ℕ} {sBank : NatBank} {eBank : EdgeBank}
    {bankAt : ℕ → PairBank} (hcap : capN = min q 9) (hinv : checkRankInv capN sBank = true)
    (hwf : ∀ j ≤ 11, checkRange 0 (numStates capN)
      (checkWellFormedAt q sBank j (bankAt j)) = true)
    {j : ℕ} (hj : j < 11) (sh : ℕ) (s : Mix.State) (tms : List RawTerm)
    (htms : ∀ tm ∈ tms, tm.2.2.2.1 ≤ 4 ∧
      ∀ e ∈ eBank.get (groupIdx sh tm.2.1 s.k tm.1),
        Supported q (j + 1) (nextStateKXY s.k s.x s.y tm.1 tm.2.2.1 e) ∧
        ∀ p ∈ e.shifts, p.1 < 20)
    (htop : (termsAcc capN eBank (bankAt (j + 1))
      panelOnes panelMask sh s tms).1 < R144) :
    ∀ i < 48,
      _root_.Alias29.Radix.unpack R144
        (termsAcc capN eBank (bankAt (j + 1))
          panelOnes panelMask sh s tms).2 i =
        termsLaneSum capN eBank (bankAt (j + 1)) sh s (i + 1) tms ∧
      termsLaneSum capN eBank (bankAt (j + 1)) sh s (i + 1) tms ≤
        (termsAcc capN eBank (bankAt (j + 1))
          panelOnes panelMask sh s tms).1 := by
  induction tms with
  | nil =>
      intro i _
      rw [_root_.Alias29.Radix.field]
      simp [termsAcc, termsLaneSum]
  | cons tm rest ih =>
      simp only [termsAcc, termsLaneSum, canonNat_eq] at htop ⊢
      have htm := htms tm (List.mem_cons.mpr (Or.inl rfl))
      have hrest := fun tm' h' => htms tm' (List.mem_cons.mpr (Or.inr h'))
      let ea := edgesAcc capN (bankAt (j + 1)) panelOnes panelMask
        s.k s.x s.y tm.1 tm.2.2.1 tm.2.2.2.1 (eBank.get (groupIdx sh tm.2.1 s.k tm.1))
      have hprod_lt : tm.2.2.2.2 * ea.1 < R144 := lt_of_le_of_lt (Nat.le_add_right _ _) htop
      have hr_lt : (termsAcc capN eBank (bankAt (j + 1)) panelOnes panelMask sh s rest).1 < R144 :=
        lt_of_le_of_lt (Nat.le_add_left _ _) htop
      rcases Nat.eq_zero_or_pos tm.2.2.2.2 with hz | hpos
      · simp only [hz, Nat.zero_mul, Nat.zero_add] at htop ⊢
        exact ih hrest htop
      · have hc_lt : ea.1 < R144 :=
          lt_of_le_of_lt
            (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right ea.1 (show 1 ≤ tm.2.2.2.2 from hpos))
            hprod_lt
        exact unpack_add_bounded
          (unpack_scale_bounded tm.2.2.2.2
            (edgesAcc_unpack hcap hinv hwf hj s tm.1 tm.2.2.1 tm.2.2.2.1 htm.1 _ htm.2 hc_lt) hprod_lt)
          (ih hrest hr_lt) htop

theorem stepSum_eq_nat (q u capN : ℕ)
    (rad : ℕ → ℕ → ℕ → ℕ) (quota : ℕ → List (ℕ × ℕ × ℕ))
    (eBank : EdgeBank) (bankAt : ℕ → PairBank)
    {j : ℕ} (hj : j < 11) {s : Mix.State} {r : ℕ} (hr : r ≤ 48)
    (htms : ∀ tm ∈ (rawOffers q u rad quota j s).2, tm.2.2.2.1 ≤ 4 ∧
      ∀ e ∈ eBank.get (groupIdx (shapeOf u j) tm.2.1 s.k tm.1),
        Supported q (j + 1) (nextStateKXY s.k s.x s.y tm.1 tm.2.2.1 e) ∧
        ∀ p ∈ e.shifts, p.1 < 20) :
    stepSum (pageOf q capN bankAt) (j + 1) r
      ((offersOf q u rad quota eBank).payment j s)
      ((offersOf q u rad quota eBank).items j s) =
      (((rawOffers q u rad quota j s).1 +
        termsLaneSum capN eBank (bankAt (j + 1))
          (shapeOf u j) s r (rawOffers q u rad quota j s).2 : ℕ) : ℚ) := by
  unfold stepSum offersOf
  dsimp only
  push_cast
  congr 1
  have hterms : ∀ tms : List RawTerm,
      (∀ tm ∈ tms, tm.2.2.2.1 ≤ 4 ∧
        ∀ e ∈ eBank.get (groupIdx (shapeOf u j) tm.2.1 s.k tm.1),
          Supported q (j + 1) (nextStateKXY s.k s.x s.y tm.1 tm.2.2.1 e) ∧
          ∀ p ∈ e.shifts, p.1 < 20) →
      ((tms.map (mkItemOf eBank (shapeOf u j) s)).map
        (Item.value (pageOf q capN bankAt) (j + 1) r)).sum =
        (termsLaneSum capN eBank (bankAt (j + 1)) (shapeOf u j) s r tms : ℚ) := by
    intro tms hsub
    induction tms with
    | nil => simp [termsLaneSum]
    | cons tm rest ih =>
        have htm := hsub tm (List.mem_cons.mpr (Or.inl rfl))
        have hrest := fun tm' h' => hsub tm' (List.mem_cons.mpr (Or.inr h'))
        simp only [List.map_cons, List.sum_cons, termsLaneSum, ih hrest,
          Nat.cast_add, Nat.cast_mul]
        congr 1
        unfold Item.value mkItemOf
        dsimp only
        congr 1
        have hedges : ∀ es : List CompactEdge,
            (∀ e ∈ es, Supported q (j + 1) (nextStateKXY s.k s.x s.y tm.1 tm.2.2.1 e) ∧
              ∀ p ∈ e.shifts, p.1 < 20) →
            ((es.map fun e => (nextStateKXY s.k s.x s.y tm.1 tm.2.2.1 e, edgeVec e)).map
              fun p => laneMix (pageOf q capN bankAt) (j + 1) p.1 r tm.2.2.2.1 p.2).sum =
              (edgesLaneSum capN (bankAt (j + 1)) s tm.1 tm.2.2.1 r tm.2.2.2.1 es : ℚ) := by
          intro es hesub
          induction es with
          | nil => simp [edgesLaneSum]
          | cons e erest ihe =>
              have he := hesub e (List.mem_cons.mpr (Or.inl rfl))
              have herest := fun e' h' => hesub e' (List.mem_cons.mpr (Or.inr h'))
              simp only [List.map_cons, List.sum_cons, edgesLaneSum, ihe herest, Nat.cast_add]
              congr 1
              unfold laneMix
              rw [pageOf_eq_lane q capN bankAt (by omega) he.1 (by omega : 0 ≤ 48)]
              have hcl : ∀ ν ∈ range 20,
                  edgeVec e (ν + 1) * pageOf q capN bankAt (j + 1)
                    (nextStateKXY s.k s.x s.y tm.1 tm.2.2.1 e)
                    (cl r (((ν : ℤ) + 1) - 5 + (tm.2.2.2.1 : ℤ))) =
                  ((edgeShiftSum e.shifts ν *
                    readBankLane capN (bankAt (j + 1))
                      (nextStateKXY s.k s.x s.y tm.1 tm.2.2.1 e)
                      (cl r (((ν : ℤ) + 1) - 5 + (tm.2.2.2.1 : ℤ))) : ℕ) : ℚ) := by
                intro ν _
                rw [pageOf_eq_lane q capN bankAt (by omega) he.1 (cl_le _ _)]
                simp [edgeVec]
              rw [sum_congr rfl hcl, ← Nat.cast_sum, sum_edgeShiftSum e.shifts he.2,
                ← shiftsLaneSum_eq_map]
              simp [edgeVec]
        exact hedges _ htm.2
  exact hterms _ htms

theorem step_checked {q u capN : ℕ}
    {rad : ℕ → ℕ → ℕ → ℕ} {quota : ℕ → List (ℕ × ℕ × ℕ)}
    {sBank : NatBank} {eBank : EdgeBank} {bankAt : ℕ → PairBank}
    (hcap : capN = min q 9) (hinv : checkRankInv capN sBank = true)
    (hstep : ∀ j < 11, checkRange 0 (numStates capN)
      (checkStepAt q u capN rad quota sBank eBank panelOnes panelMask
        j (bankAt j) (bankAt (j + 1))) = true)
    {j : ℕ} (hj : j < 11) {s : Mix.State} (hs : Supported q j s) :
    (∀ tm ∈ (rawOffers q u rad quota j s).2, tm.2.2.2.1 ≤ 4 ∧
      ∀ e ∈ eBank.get (groupIdx (shapeOf u j) tm.2.1 s.k tm.1),
        Supported q (j + 1) (nextStateKXY s.k s.x s.y tm.1 tm.2.2.1 e) ∧
        ∀ p ∈ e.shifts, p.1 < 20) ∧
    (let ap := stepAcc q u capN rad quota eBank panelOnes panelMask j (bankAt (j + 1)) s
     ap.1 < R144 ∧ ap.1 ≤ 2 ^ 68 * readBankLane capN (bankAt j) s 0 ∧
     ∀ i < 48, _root_.Alias29.Radix.unpack R144 ap.2 i ≤
       2 ^ 68 * readBankLane capN (bankAt j) s (i + 1)) := by
  have hcnt : Mix.count s ≤ capN := hcap ▸ hs.count_le
  obtain ⟨hrlt, hsinv⟩ := rank_state_inv hinv hcnt
  have hsb : supportedB q j s = true := (supportedB_iff q j s).mpr hs
  have h := checkRange_zero (hstep j hj) hrlt
  unfold checkStepAt at h
  dsimp only at h
  rw [hsinv, if_pos hsb] at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  refine ⟨?_, h.1.1.2, h.1.2, ?_⟩
  · intro tm htm
    have ht := h.1.1.1 tm htm
    refine ⟨ht.1, ?_⟩
    intro e he
    have hee := ht.2 e he
    exact ⟨(supportedB_iff _ _ _).mp hee.1, hee.2⟩
  · intro i hi
    rw [← fieldAt_eq 144]
    exact h.2 i hi

/-- Polymorphic `Receipt` constructor from split per-cell kernel checks. -/
theorem receiptOfCellChecks {q u capN : ℕ}
    {rad : ℕ → ℕ → ℕ → ℕ} {quota : ℕ → List (ℕ × ℕ × ℕ)}
    {sBank gBank : NatBank} {eBank : EdgeBank} {bankAt : ℕ → PairBank}
    (hcap : capN = min q 9) (hinv : checkRankInv capN sBank = true)
    (hwf : ∀ j ≤ 11, checkRange 0 (numStates capN)
      (checkWellFormedAt q sBank j (bankAt j)) = true)
    (hstep : ∀ j < 11, checkRange 0 (numStates capN)
      (checkStepAt q u capN rad quota sBank eBank panelOnes panelMask
        j (bankAt j) (bankAt (j + 1))) = true)
    (hguard : checkRange 0 (numStates capN)
      (checkGuardAt q sBank gBank (bankAt 11)) = true) :
    Receipt q (pageOf q capN bankAt) (offersOf q u rad quota eBank) (guardOf q gBank) where
  nz := by
    intro j _ s _ r _
    unfold pageOf
    exact Nat.cast_nonneg _
  anti := by
    intro j hj s hs r hr
    rw [pageOf_eq_lane q capN bankAt hj hs (by omega),
      pageOf_eq_lane q capN bankAt hj hs (by omega)]
    exact Nat.cast_le.mpr ((bank_wellFormed hcap hinv hwf hj hs).2.1 r hr)
  wt := by
    intro j hj s hs it hit
    have hchk := (step_checked hcap hinv hstep hj hs).1
    unfold offersOf at hit
    dsimp only at hit
    rw [List.mem_map] at hit
    rcases hit with ⟨tm, htm, rfl⟩
    refine ⟨Nat.cast_nonneg _, ?_⟩
    intro p hp
    unfold mkItemOf at hp
    dsimp only at hp
    rw [List.mem_map] at hp
    rcases hp with ⟨e, he, rfl⟩
    exact ⟨((hchk tm htm).2 e he).1, edgeVec_nonneg e⟩
  step := by
    intro j hj s hs r hr
    obtain ⟨htms, hlt, h0, hpos⟩ := step_checked hcap hinv hstep hj hs
    unfold StepHolds
    rw [stepSum_eq_nat q u capN rad quota eBank bankAt hj hr htms,
      pageOf_eq_lane q capN bankAt (by omega) hs hr]
    have hcast : (2 : ℚ) ^ 68 * (readBankLane capN (bankAt j) s r : ℚ) =
        ((2 ^ 68 * readBankLane capN (bankAt j) s r : ℕ) : ℚ) := by push_cast; ring
    rw [hcast]
    apply Nat.cast_le.mpr
    cases r with
    | zero =>
        rw [termsLaneSum_zero]
        exact h0
    | succ i =>
        have hi : i < 48 := by omega
        have hlt' : (rawOffers q u rad quota j s).1 +
            (termsAcc capN eBank (bankAt (j + 1))
              panelOnes panelMask (shapeOf u j) s (rawOffers q u rad quota j s).2).1 < R144 := hlt
        have hunp :=
          unpack_add_bounded
            (unpack_const_bounded (rawOffers q u rad quota j s).1 (by omega))
            (termsAcc_unpack hcap hinv hwf hj (shapeOf u j) s
              (rawOffers q u rad quota j s).2 htms (by omega))
            hlt' i hi
        have h1 : _root_.Alias29.Radix.unpack R144
            (stepAcc q u capN rad quota eBank panelOnes panelMask j
              (bankAt (j + 1)) s).2 i =
            (rawOffers q u rad quota j s).1 +
              termsLaneSum capN eBank (bankAt (j + 1))
                (shapeOf u j) s (i + 1) (rawOffers q u rad quota j s).2 := hunp.1
        rw [← h1]
        exact hpos i hi
  last := by
    intro s hs r hr
    have hcnt : Mix.count s ≤ capN := hcap ▸ hs.count_le
    obtain ⟨hrlt, hsinv⟩ := rank_state_inv hinv hcnt
    have hsb : supportedB q 11 s = true := (supportedB_iff q 11 s).mpr hs
    have h := checkRange_zero hguard hrlt
    unfold checkGuardAt at h
    dsimp only at h
    rw [hsinv, if_pos hsb] at h
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
    have hr49 : r < 49 := by omega
    have hle := h r hr49
    unfold guardOf
    rw [pageOf_eq_lane q capN bankAt (by decide) hs hr]
    have hden : (0 : ℚ) < (guardDen q s : ℚ) := by
      unfold guardDen
      exact Nat.cast_pos.mpr (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
    rw [div_le_iff₀ hden, ← Nat.cast_mul]
    exact Nat.cast_le.mpr hle

/-! ### Polymorphic Root-Fiber Carriers, `ScalarRootBound`, and `CellTableC` Builders -/

set_option linter.constructorNameAsVariable false

/-- Concrete root-fiber sample space for Product cell `(k, q)`. -/
abbrev CCell (k : Fin 3) (q : ℕ) : Type := Option (Fin (Event.width k) × Batch.Bucket q)

def ticket0Cell : _root_.Alias29.Digest.Ticket :=
  ((⟨0, by decide⟩, ⟨0, by decide⟩), ⟨0, by decide⟩)

def ticket1Cell : _root_.Alias29.Digest.Ticket :=
  ((⟨1, by decide⟩, ⟨0, by decide⟩), ⟨0, by decide⟩)

def site0Cell (k : Fin 3) : Fin (Event.width k) :=
  ⟨0, (Event.limits k).1⟩

def witnessBucketCell {q : ℕ} (j : Fin q) (h : Fin q) : _root_.Alias29.Digest.Ticket :=
  if h.val ≤ j.val then ticket0Cell else ticket1Cell

def rootHitsCell (k : Fin 3) {q : ℕ} (s₀ : Fin (Event.width k)) (a : Batch.Bucket q) : ℕ :=
  (univ.filter (fun h : Fin q => Event.owner k (a h) = s₀)).card

theorem card_le_fin {q : ℕ} (j : Fin q) :
    (@Finset.filter (Fin q) (fun h => h.val ≤ j.val)
      (fun h => Nat.decLe h.val j.val) Finset.univ).card = j.val + 1 := by
  let S := @Finset.filter (Fin q) (fun h => h.val ≤ j.val)
    (fun h => Nat.decLe h.val j.val) Finset.univ
  have himg : S.image Fin.val = Finset.range (j.val + 1) := by
    ext m
    simp only [S, mem_image, mem_filter, mem_univ, true_and, mem_range]
    constructor
    · rintro ⟨h, hle, rfl⟩; omega
    · intro hm
      exact ⟨⟨m, lt_of_le_of_lt (Nat.le_of_lt_succ hm) j.isLt⟩, Nat.le_of_lt_succ hm, rfl⟩
  rw [← Finset.card_image_of_injective S (fun _ _ h => Fin.ext h), himg, Finset.card_range]

private theorem mem_filter_univ_aux {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P]
    (x : α) : x ∈ Finset.univ.filter P ↔ P x :=
  ⟨fun h => (Finset.mem_filter.mp h).2,
    fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩⟩

private theorem mem_filter_univ {α : Type} {instFT : Fintype α}
    {P : α → Prop} {instDec : DecidablePred P} (x : α) :
    x ∈ @Finset.filter α P instDec (@Finset.univ α instFT) ↔ P x :=
  @mem_filter_univ_aux α instFT P instDec x

def fiberSetCell (k : Fin 3) {q : ℕ} (j : Fin q) :
    Finset (Fin (Event.width k) × Batch.Bucket q) :=
  univ.filter (fun p => rootHitsCell k p.1 p.2 = j.val + 1)

theorem mem_fiberSetCell (k : Fin 3) {q : ℕ} (j : Fin q)
    (p : Fin (Event.width k) × Batch.Bucket q) :
    p ∈ fiberSetCell k j ↔ rootHitsCell k p.1 p.2 = j.val + 1 :=
  mem_filter_univ p

theorem sum_fiberSetCell_const (k : Fin 3) {q : ℕ} (j : Fin q) (c : ℚ) :
    (∑ p : Fin (Event.width k) × Batch.Bucket q,
      if rootHitsCell k p.1 p.2 = j.val + 1 then c else 0) =
      ((fiberSetCell k j).card : ℚ) * c := by
  have h1 : (∑ p : Fin (Event.width k) × Batch.Bucket q,
      if rootHitsCell k p.1 p.2 = j.val + 1 then c else 0) =
      ∑ p ∈ fiberSetCell k j, c := by
    unfold fiberSetCell
    exact (Finset.sum_filter (s := Finset.univ)
      (p := fun p : Fin (Event.width k) × Batch.Bucket q => rootHitsCell k p.1 p.2 = j.val + 1)
      (f := fun _ => c)).symm
  exact h1.trans ((Finset.sum_const c).trans (nsmul_eq_mul _ _))

attribute [local irreducible] fiberSetCell

theorem rootHitsCell_witness (k : Fin 3) {q : ℕ} (j : Fin q) :
    rootHitsCell k (site0Cell k) (witnessBucketCell j) = j.val + 1 := by
  have hw16 : 1 < Event.width k := by
    fin_cases k <;> unfold Event.width <;> decide
  have h0 : Event.owner k ticket0Cell = site0Cell k := by
    apply Fin.ext
    change 0 % Event.width k = 0
    exact Nat.zero_mod _
  have h1 : Event.owner k ticket1Cell ≠ site0Cell k := by
    intro e
    have hv := congrArg Fin.val e
    change 1 % Event.width k = 0 at hv
    rw [Nat.mod_eq_of_lt hw16] at hv
    omega
  have hiff : ∀ h : Fin q,
      Event.owner k (witnessBucketCell j h) = site0Cell k ↔ h.val ≤ j.val := by
    intro h
    unfold witnessBucketCell
    by_cases hh : h.val ≤ j.val
    · rw [if_pos hh]
      exact ⟨fun _ => hh, fun _ => h0⟩
    · rw [if_neg hh]
      exact ⟨fun he => (h1 he).elim, fun hle => (hh hle).elim⟩
  have hfilt :
      univ.filter (fun h : Fin q => Event.owner k (witnessBucketCell j h) = site0Cell k) =
      @Finset.filter (Fin q) (fun h => h.val ≤ j.val)
        (fun h => Nat.decLe h.val j.val) Finset.univ := by
    ext h
    simp only [mem_filter, mem_univ, true_and]
    exact hiff h
  unfold rootHitsCell
  rw [hfilt]
  exact card_le_fin j

theorem fiberSetCell_nonempty (k : Fin 3) {q : ℕ} (j : Fin q) :
    (fiberSetCell k j).Nonempty :=
  ⟨(site0Cell k, witnessBucketCell j), (mem_fiberSetCell k j _).2 (rootHitsCell_witness k j)⟩

noncomputable def nuWtCell (k : Fin 3) {q : ℕ} (j : Fin q) : CCell k q → ℚ
  | none => ((q : ℚ) - ((j.val + 1 : ℕ) : ℚ)) / (q : ℚ)
  | some p =>
      if rootHitsCell k p.1 p.2 = j.val + 1 then
        (((j.val + 1 : ℕ) : ℚ) / (q : ℚ)) / ((fiberSetCell k j).card : ℚ)
      else 0

theorem nuWtCell_nonneg (k : Fin 3) {q : ℕ} (j : Fin q) (c : CCell k q) :
    0 ≤ nuWtCell k j c := by
  cases c with
  | none =>
      change 0 ≤ ((q : ℚ) - ((j.val + 1 : ℕ) : ℚ)) / (q : ℚ)
      have hj : ((j.val + 1 : ℕ) : ℚ) ≤ (q : ℚ) := by
        exact_mod_cast Nat.succ_le_of_lt j.isLt
      have hq0 : (0 : ℚ) ≤ (q : ℚ) := Nat.cast_nonneg q
      exact div_nonneg (by linarith) hq0
  | some p =>
      change 0 ≤ if rootHitsCell k p.1 p.2 = j.val + 1 then
        (((j.val + 1 : ℕ) : ℚ) / (q : ℚ)) / ((fiberSetCell k j).card : ℚ) else 0
      split_ifs <;> positivity

theorem nuWtCell_unit (k : Fin 3) {q : ℕ} (j : Fin q) :
    ∑ c : CCell k q, nuWtCell k j c = 1 := by
  let w : ℚ := (((j.val + 1 : ℕ) : ℚ) / (q : ℚ)) / ((fiberSetCell k j).card : ℚ)
  have hopt : (∑ c : CCell k q, nuWtCell k j c) =
      ((q : ℚ) - ((j.val + 1 : ℕ) : ℚ)) / (q : ℚ) + ((fiberSetCell k j).card : ℚ) * w :=
    (Fintype.sum_option (nuWtCell k j)).trans
      (congrArg ((nuWtCell k j none) + ·) (sum_fiberSetCell_const k j w))
  have hpos : (0 : ℚ) < ((fiberSetCell k j).card : ℚ) :=
    Nat.cast_pos.mpr (card_pos.mpr (fiberSetCell_nonempty k j))
  have hne : ((fiberSetCell k j).card : ℚ) ≠ 0 := hpos.ne'
  have hq_pos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast (Nat.zero_lt_of_lt j.isLt)
  have hq_ne : (q : ℚ) ≠ 0 := hq_pos.ne'
  rw [hopt]
  dsimp only [w]
  field_simp [hne, hq_ne]
  ring

/-- Concrete conditional root-share law `ν_j` on `CCell k q` for Product cell `(k, q)`. -/
def νCell (k : Fin 3) {q : ℕ} (j : Fin q) : Short2755.Primary.RateAudit.Law (CCell k q) where
  wt := nuWtCell k j
  pos := nuWtCell_nonneg k j
  unit := nuWtCell_unit k j

def siteOrdMassCell (k : Fin 3) {q : ℕ} (s₀ : Fin (Event.width k)) (a : Batch.Bucket q) : ℚ :=
  (Load.unitCap k / (Fintype.card (Reentry.Core k) : ℚ)) *
    ∑ z ∈ univ.filter (fun z : Reentry.Core k => z.1 = s₀), Reentry.atCore k a z

/-- Concrete scaled site ordinary score `Z_j` on `CCell k q` for Product cell `(k, q)`. -/
def ZCell (k : Fin 3) {q : ℕ} (j : Fin q) : CCell k q → ℚ
  | none => 0
  | some p => ((q : ℚ) / ((j.val + 1 : ℕ) : ℚ)) * siteOrdMassCell k p.1 p.2

theorem atCore_nonneg (k : Fin 3) {q : ℕ} (a : Batch.Bucket q) (z : Reentry.Core k) :
    0 ≤ Reentry.atCore k a z := by
  unfold Reentry.atCore Reentry.observed
  exact mul_nonneg (Lanes.massPos _) ((Reentry.guardData _).obs _ _)

theorem hZCell (k : Fin 3) {q : ℕ} : ∀ j : Fin q, ∀ c : CCell k q, 0 ≤ ZCell k j c := by
  intro j c
  cases c with
  | none => exact le_rfl
  | some p =>
      unfold ZCell siteOrdMassCell
      refine mul_nonneg (by positivity) (mul_nonneg ?_ ?_)
      · exact div_nonneg (Load.capPos k) (Nat.cast_nonneg _)
      · exact sum_nonneg fun z _ => atCore_nonneg k p.2 z

def aOf (k : Fin 3) : ℚ := if k.val = 0 then 1 else 15 / 82
def bOf (k : Fin 3) : ℚ := if k.val = 0 then 0 else 67 / 82
def t16Of (k : Fin 3) : ℚ := if k.val = 0 then Moment.width else (82 / 149) * Moment.width

theorem haOf (k : Fin 3) : 0 ≤ aOf k := by unfold aOf; split_ifs <;> norm_num
theorem hbOf (k : Fin 3) : 0 ≤ bOf k := by unfold bOf; split_ifs <;> norm_num
theorem habOf (k : Fin 3) : aOf k + bOf k = 1 := by unfold aOf bOf; split_ifs <;> norm_num
theorem ht16Of (k : Fin 3) : 0 < t16Of k := by unfold t16Of Moment.width; split_ifs <;> norm_num

theorem hwidOf (k : Fin 3) : (aOf k + 2 * bOf k) * t16Of k = Moment.width := by
  unfold aOf bOf t16Of
  by_cases h0 : k.val = 0
  · simp [h0]
  · simp [h0]; ring

def wRoot (u q : ℕ) (j : Fin q) : ℚ :=
  (u : ℚ) * ((Nat.choose q (j.val + 1) : ℚ) *
    ((u - 1 : ℕ) : ℚ) ^ (q - (j.val + 1)) / (u : ℚ) ^ q)

theorem hw0Root (u q : ℕ) (j : Fin q) : 0 ≤ wRoot u q j := by unfold wRoot; positivity

def rsRoot {q : ℕ} (j : Fin q) : Mix.State := ⟨j.val + 1, 0, 0, 0, 0⟩

def scRoot (u q : ℕ) (j : Fin q) : ℚ :=
  1 / ((u : ℚ) * rho ^ (q - (j.val + 1)) * (2 : ℚ) ^ 172)

theorem hscRoot (u q : ℕ) (j : Fin q) : 0 ≤ scRoot u q j := by unfold scRoot rho; positivity

theorem hroot_of_lt8 {q : ℕ} (j : Fin q) (h8 : j.val < 8) : Supported q 0 (rsRoot j) := by
  have hjq : j.val + 1 ≤ q := Nat.succ_le_of_lt j.isLt
  have hj8 : j.val + 1 ≤ 8 := by omega
  refine ⟨by omega, le_min hjq hj8, ?_, ?_⟩
  · simp only [Mix.count, rsRoot, Nat.add_zero]
    exact le_min hjq (by omega)
  · rw [if_pos rfl]
    exact ⟨show 1 ≤ j.val + 1 by omega, rfl, rfl, rfl, rfl⟩

def LRootLe8 (u q : ℕ) (V : ChainDetailed.Page) (j : Fin q) (r : ℕ) : ℚ :=
  scRoot u q j * V 0 (rsRoot j) r

def LRootGe9 (u q : ℕ) (V : ChainDetailed.Page) (scalar0 : ℕ → ℕ) (j : Fin q) (r : ℕ) : ℚ :=
  if j.val < 8 then scRoot u q j * V 0 (rsRoot j) r
  else (scalar0 (j.val + 1) : ℚ) / ((u : ℚ) * (2 : ℚ) ^ 244)

/-- Named status-(c) OPEN scalar root-mean bound for `q ≥ 9` cells on roots `k' = j.val + 1 ≥ 9`:
for `¬ (j.val < 8)`, the conditional expected score `(ν j).ev (Z j)` is bounded by
`Load.unitCap k * L j 0` (`scalar0 (j.val + 1) / (u * 2^244)`). -/
def ScalarRootBound {q : ℕ} {C : Type} [Fintype C] (k : Fin 3)
    (ν : Fin q → Short2755.Primary.RateAudit.Law C)
    (Z : Fin q → C → ℚ) (L : Fin q → ℕ → ℚ) : Prop :=
  ∀ j : Fin q, ¬ (j.val < 8) → (ν j).ev (Z j) ≤ Load.unitCap k * L j 0

theorem scalarLane_of_bound {q : ℕ} {C : Type} [Fintype C] (k : Fin 3)
    (ν : Fin q → Short2755.Primary.RateAudit.Law C)
    (Z : Fin q → C → ℚ) (hZ : ∀ j c, 0 ≤ Z j c)
    (L : Fin q → ℕ → ℚ) (t16 : ℚ) (ht : 0 < t16)
    (hLconst : ∀ j : Fin q, ¬ (j.val < 8) → ∀ r, L j r = L j 0)
    (hscalar : ScalarRootBound k ν Z L) :
    ∀ j : Fin q, ¬ (j.val < 8) → ∀ r, r ≤ 48 →
      Reentry.fee1 (ν j) (Z j) (Reentry.Th t16 r) ≤ Load.unitCap k * L j r := by
  intro j hj r _
  have hTh : 0 ≤ Reentry.Th t16 r := by
    unfold Reentry.Th
    split_ifs
    · exact le_rfl
    · positivity
  have hle : Reentry.fee1 (ν j) (Z j) (Reentry.Th t16 r) ≤ (ν j).ev (Z j) := by
    unfold Reentry.fee1 Short2755.Primary.RateAudit.Law.ev
    exact Finset.sum_le_sum fun c _ =>
      mul_le_mul_of_nonneg_left (Draw2754P.DiagLemmas.fee_le_self hTh (hZ j c)) ((ν j).pos c)
  rw [hLconst j hj r]
  exact hle.trans (hscalar j hj)

def cellTableLe8OfReceipt (k : Fin 3) (i : Fin 28) {q : ℕ} (hq8 : q ≤ 8)
    {V : ChainDetailed.Page} {O : Offers} {G : Mix.State → ℕ → ℚ}
    (R : Receipt q V O G) {C : Type} [Fintype C]
    (ν : Fin q → Short2755.Primary.RateAudit.Law C)
    (Z : Fin q → C → ℚ) (hZ : ∀ j c, 0 ≤ Z j c)
    (Cst : Reentry.PPage) : Reentry.CellTableC k i where
  ι := Fin q
  C := C
  finι := inferInstance
  finC := inferInstance
  w := wRoot (Event.width k) q
  ν := ν
  Z := Z
  L := LRootLe8 (Event.width k) q V
  a := aOf k
  b := bOf k
  t16 := t16Of k
  hw0 := hw0Root (Event.width k) q
  hZ := hZ
  ha := haOf k
  hb := hbOf k
  hab := habOf k
  ht := ht16Of k
  hwid := hwidOf k
  q := q
  V := V
  Cst := Cst
  O := O
  G := G
  R := R
  st := fun _ => True
  rs := rsRoot
  sc := scRoot (Event.width k) q
  hroot := fun j _ => hroot_of_lt8 j (lt_of_lt_of_le j.isLt hq8)
  hsc := fun j _ => hscRoot (Event.width k) q j
  hL := fun _ _ _ => rfl
  scalarLane := fun _ h => (h trivial).elim

def cellTableLe8FromReceipt (k : Fin 3) (i : Fin 28) {q : ℕ} (hq8 : q ≤ 8)
    {V : ChainDetailed.Page} {O : Offers} {G : Mix.State → ℕ → ℚ}
    (R : Receipt q V O G) (Cst : Reentry.PPage) : Reentry.CellTableC k i :=
  cellTableLe8OfReceipt k i hq8 R (νCell k) (ZCell k) (hZCell k) Cst

#print axioms checkRankInv9_ok
#print axioms checkStepFast_to_checkStep
#print axioms receiptOfCellChecks
#print axioms νCell
#print axioms hZCell
#print axioms scalarLane_of_bound
#print axioms cellTableLe8FromReceipt
end
end Uniform2754.ChainDetailed.Product.CellCommon
