import Uniform2752FinalPProductCellCompact

/-!
Statement and proofs; built by the lead before landing.

Statement first. Prototype shared theorems for `ProductRedesign2752` sub-cuts `C1c`, `C1a`, and
`C1b.2` (`fastRank`), eliminating per-cell `StepG` (`wf_ok_0..11` + `guard_ok`) and the 48-lane
`checkStepFast` unpack loop without modifying existing Product modules:
* `chooseSmall`, `skipFast`, `fastRank`, and `fastRank_eq`: `O(1)` pattern-matched binomial lookup
  equal to `Mix.rank` unconditionally for all `n : ℕ` and `s : Mix.State`, with `fastRank`-backed
  wrappers `edgesAccFast`, `contractLeafFast`, `buildContractBankFast`, and `termsAccFastR`;
* `packPanel48`, `padSlotFn`, `padPanel_eq_encode`, and `padPanel_wf_ok`: symbolic proof that any
  `(top, padPanel padLoOnes padHiOnes top panel)` with `top < R144`, `panel = encode R144 48 f`,
  `f 0 ≤ top`, and `f (i + 1) ≤ f i` satisfies `checkWellFormedAt`;
* `kdRep`, `kdGuardLeaf`, `buildKDGuardBank`, `buildGuardBankFromKD`, `checkGuardFeeAntitone`,
  `checkKDGuardTop76`, and `guardBank_wf76_and_ok`: evaluates `arrivals` once per `(k, x+y, h, w)`
  profile (`y = 0` representative) and discharges both `checkWellFormedAt` (with `< 2^76` top)
  and `checkGuardAt` across all `numStates capN` states;
* `roundStepPair`, `roundStepPair_ne_sentinel10`, `PairBank.noSentinel10`, `checkedStepLeaf`,
  `checkedStepBank_wf_and_step`, and `checkStepAt_congr_rad_quota`: single-pass sentinel-guarded
  step certificate discharging both `checkWellFormedAt` on `cur` and `checkStepAt` on `(cur, next)`
  plus width-invariance congruence for `C1a`.
Namespace `Uniform2754.ChainDetailed.Product.CellCommon`.
Status of pieces: all declarations in this module are status (a) (zero open inputs).
-/
set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.CellCommon

set_option Elab.async false

open Finset
open Uniform2754.ChainCompact
open Short2755.Primary.RootGame.Alias29
set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

/-! ### 1. `O(1)` Pattern-Matched `fastRank` (`C1b.2`) -/

def chooseSmall : ℕ → ℕ → ℕ
  | 2, 0 => 1 | 2, 1 => 3 | 2, 2 => 6 | 2, 3 => 10 | 2, 4 => 15
  | 2, 5 => 21 | 2, 6 => 28 | 2, 7 => 36 | 2, 8 => 45 | 2, 9 => 55
  | 3, 0 => 1 | 3, 1 => 4 | 3, 2 => 10 | 3, 3 => 20 | 3, 4 => 35
  | 3, 5 => 56 | 3, 6 => 84 | 3, 7 => 120 | 3, 8 => 165 | 3, 9 => 220
  | 4, 0 => 1 | 4, 1 => 5 | 4, 2 => 15 | 4, 3 => 35 | 4, 4 => 70
  | 4, 5 => 126 | 4, 6 => 210 | 4, 7 => 330 | 4, 8 => 495 | 4, 9 => 715
  | 5, 0 => 1 | 5, 1 => 6 | 5, 2 => 21 | 5, 3 => 56 | 5, 4 => 126
  | 5, 5 => 252 | 5, 6 => 462 | 5, 7 => 792 | 5, 8 => 1287 | 5, 9 => 2002
  | d, m => (m + d).choose d

theorem chooseSmall_eq (d m : ℕ) : chooseSmall d m = (m + d).choose d := by
  match d, m with
  | 2, 0 => decide | 2, 1 => decide | 2, 2 => decide | 2, 3 => decide | 2, 4 => decide
  | 2, 5 => decide | 2, 6 => decide | 2, 7 => decide | 2, 8 => decide | 2, 9 => decide
  | 3, 0 => decide | 3, 1 => decide | 3, 2 => decide | 3, 3 => decide | 3, 4 => decide
  | 3, 5 => decide | 3, 6 => decide | 3, 7 => decide | 3, 8 => decide | 3, 9 => decide
  | 4, 0 => decide | 4, 1 => decide | 4, 2 => decide | 4, 3 => decide | 4, 4 => decide
  | 4, 5 => decide | 4, 6 => decide | 4, 7 => decide | 4, 8 => decide | 4, 9 => decide
  | 5, 0 => decide | 5, 1 => decide | 5, 2 => decide | 5, 3 => decide | 5, 4 => decide
  | 5, 5 => decide | 5, 6 => decide | 5, 7 => decide | 5, 8 => decide | 5, 9 => decide
  | 0, _ => rfl
  | 1, _ => rfl
  | _ + 6, _ => rfl
  | 2, _ + 10 => rfl
  | 3, _ + 10 => rfl
  | 4, _ + 10 => rfl
  | 5, _ + 10 => rfl

def skipFast (d n a : ℕ) : ℕ :=
  chooseSmall d n - chooseSmall d (n - a)

theorem skipFast_eq (d n a : ℕ) : skipFast d n a = Mix.skip d n a := by
  unfold skipFast Mix.skip
  rw [chooseSmall_eq, chooseSmall_eq]

def fastRank (n : ℕ) (s : Mix.State) : ℕ :=
  skipFast 5 n s.k + skipFast 4 (n - s.k) s.x + skipFast 3 (n - s.k - s.x) s.y +
    skipFast 2 (n - s.k - s.x - s.y) s.h + s.w

theorem fastRank_eq (n : ℕ) (s : Mix.State) : fastRank n s = Mix.rank n s := by
  unfold fastRank Mix.rank
  simp only [skipFast_eq]

def edgesAccFast (capN : ℕ) (nextBank : PairBank) (pOnes pMask : ℕ)
    (k x y m older shift : ℕ) : List CompactEdge → ℕ × ℕ
  | [] => (0, 0)
  | e :: rest =>
      let ns := nextStateKXY k x y m older e
      let r := edgesAccFast capN nextBank pOnes pMask k x y m older shift rest
      canonNat (fastRank capN ns) fun rnk =>
        let np := nextBank.get rnk
        let sh := shiftsAcc np.1 np.2 pMask shift e.shifts
        ((e.flatW * np.1 + sh.1) + r.1, (e.flatW * np.1 * pOnes + sh.2) + r.2)

theorem edgesAccFast_eq (capN : ℕ) (nextBank : PairBank) (pOnes pMask : ℕ)
    (k x y m older shift : ℕ) (es : List CompactEdge) :
    edgesAccFast capN nextBank pOnes pMask k x y m older shift es =
      edgesAcc capN nextBank pOnes pMask k x y m older shift es := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
      simp only [edgesAccFast, edgesAcc, fastRank_eq, ih]

def contractIdxFast (capN j k x y m role older shift : ℕ) : ℕ :=
  let base := fastRank capN ⟨k, x, y, m, older⟩ * 3 + role
  if j = 3 then base * 4 + shift else base

theorem contractIdxFast_eq (capN j k x y m role older shift : ℕ) :
    contractIdxFast capN j k x y m role older shift =
      contractIdx capN j k x y m role older shift := by
  simp only [contractIdxFast, contractIdx, fastRank_eq]

def contractLeafFast (q u capN shiftMask3 j : ℕ) (sBank : NatBank) (eBank : EdgeBank)
    (pOnes pMask : ℕ) (nextBank : PairBank) (cIdx : ℕ) : ℕ × ℕ :=
  let shift := if j = 3 then cIdx % 4 else 0
  let qr := if j = 3 then cIdx / 4 else cIdx
  let role := qr % 3
  let r5 := qr / 3
  if r5 ≥ numStates capN then (0, 0) else
  let cs := getState sBank r5
  if !(activeContractCoreB q capN j cs.k cs.x cs.y cs.h role cs.w &&
       activeShiftB shiftMask3 j shift) then (0, 0) else
  edgesAccFast capN nextBank pOnes pMask cs.k cs.x cs.y cs.h cs.w shift
    (eBank.get (groupIdx (shapeOf u j) role cs.k cs.h))

theorem contractLeafFast_eq (q u capN shiftMask3 j : ℕ) (sBank : NatBank) (eBank : EdgeBank)
    (pOnes pMask : ℕ) (nextBank : PairBank) (cIdx : ℕ) :
    contractLeafFast q u capN shiftMask3 j sBank eBank pOnes pMask nextBank cIdx =
      contractLeaf q u capN shiftMask3 j sBank eBank pOnes pMask nextBank cIdx := by
  unfold contractLeafFast contractLeaf
  dsimp only
  split_ifs <;> simp only [edgesAccFast_eq]

def buildContractBankFast (q u capN shiftMask3 j : ℕ) (sBank : NatBank) (eBank : EdgeBank)
    (pOnes pMask : ℕ) (nextBank : PairBank) : PairBank :=
  PairBank.build (contractLeafFast q u capN shiftMask3 j sBank eBank pOnes pMask nextBank)
    (contractDepth capN j) 0 1

theorem buildContractBankFast_eq (q u capN shiftMask3 j : ℕ) (sBank : NatBank) (eBank : EdgeBank)
    (pOnes pMask : ℕ) (nextBank : PairBank) :
    buildContractBankFast q u capN shiftMask3 j sBank eBank pOnes pMask nextBank =
      buildContractBank q u capN shiftMask3 j sBank eBank pOnes pMask nextBank := by
  unfold buildContractBankFast buildContractBank
  have hfun :
      contractLeafFast q u capN shiftMask3 j sBank eBank pOnes pMask nextBank =
        contractLeaf q u capN shiftMask3 j sBank eBank pOnes pMask nextBank := by
    funext cIdx
    exact contractLeafFast_eq q u capN shiftMask3 j sBank eBank pOnes pMask nextBank cIdx
  rw [hfun]

def termsAccFastR (capN j : ℕ) (cBank : PairBank) (s : Mix.State) : List RawTerm → ℕ × ℕ
  | [] => (0, 0)
  | tm :: rest =>
      let r := termsAccFastR capN j cBank s rest
      canonNat (contractIdxFast capN j s.k s.x s.y tm.1 tm.2.1 tm.2.2.1 tm.2.2.2.1) fun cIdx =>
        let c := cBank.get cIdx
        (tm.2.2.2.2 * c.1 + r.1, tm.2.2.2.2 * c.2 + r.2)

theorem termsAccFastR_eq (capN j : ℕ) (cBank : PairBank) (s : Mix.State) (tms : List RawTerm) :
    termsAccFastR capN j cBank s tms = termsAccFast capN j cBank s tms := by
  induction tms with
  | nil => rfl
  | cons tm rest ih =>
      simp only [termsAccFastR, termsAccFast, contractIdxFast_eq, ih]

/-! ### 2. Symbolic `padPanel` Unpack and `checkWellFormedAt` Discharge -/

theorem ceilDiv_mono_left {a b d : ℕ} (h : a ≤ b) : ceilDiv a d ≤ ceilDiv b d :=
  Nat.div_le_div_right (by omega)

theorem le_ceilDiv_mul {a d : ℕ} (hd : 0 < d) : a ≤ ceilDiv a d * d := by
  have h1 := Nat.div_add_mod (a + d - 1) d
  have h2 := Nat.mod_lt (a + d - 1) hd
  unfold ceilDiv
  rw [Nat.mul_comm]
  omega

def packPanel48 (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => packPanel48 f n + (f n <<< (144 * n))

theorem packPanel48_eq_encode (f : ℕ → ℕ) (n : ℕ) :
    packPanel48 f n = _root_.Alias29.Radix.encode R144 n f := by
  induction n with
  | zero => simp [packPanel48, _root_.Alias29.Radix.encode]
  | succ n ih =>
      rw [packPanel48, ih, Nat.shiftLeft_eq,
        show (2 : ℕ) ^ (144 * n) = R144 ^ n by unfold R144; rw [← pow_mul]]
      unfold _root_.Alias29.Radix.encode
      rw [sum_range_succ]

def padSlotFn (top : ℕ) (f : ℕ → ℕ) (k : ℕ) : ℕ :=
  if k < 4 then top
  else if k < 52 then f (k - 4)
  else f 47

private theorem encode_add_R144 (m n : ℕ) (g : ℕ → ℕ) :
    _root_.Alias29.Radix.encode R144 (m + n) g =
      _root_.Alias29.Radix.encode R144 m g +
        _root_.Alias29.Radix.encode R144 n (fun j => g (m + j)) * R144 ^ m := by
  unfold _root_.Alias29.Radix.encode
  rw [sum_range_add, sum_mul]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [pow_add, mul_comm (R144 ^ m), mul_assoc]

private theorem repr_R144 :
    ∀ (n x : ℕ),
      _root_.Alias29.Radix.encode R144 n (_root_.Alias29.Radix.unpack R144 x) +
        x / R144 ^ n * R144 ^ n = x
  | 0, x => by simp [_root_.Alias29.Radix.encode]
  | n + 1, x => by
      rw [Nat.add_comm n 1, encode_add_R144 1 n, pow_add, pow_one, ← Nat.div_div_eq_div_mul]
      have he : (fun i => _root_.Alias29.Radix.unpack R144 x (1 + i)) =
          _root_.Alias29.Radix.unpack R144 (x / R144) := by
        funext i
        rw [Nat.add_comm, _root_.Alias29.Radix.unpack]
      rw [he, mul_comm R144 (R144 ^ n), ← mul_assoc, add_assoc, ← add_mul, repr_R144 n (x / R144)]
      simp [_root_.Alias29.Radix.encode, _root_.Alias29.Radix.unpack, mul_comm, Nat.mod_add_div]

theorem encode_unpack_R144_48 {x : ℕ} (hx : x < R144 ^ 48) :
    _root_.Alias29.Radix.encode R144 48 (_root_.Alias29.Radix.unpack R144 x) = x := by
  simpa only [Nat.div_eq_of_lt hx, zero_mul, add_zero] using repr_R144 48 x

theorem padPanel_eq_encode (top panel : ℕ) (f : ℕ → ℕ)
    (hf : ∀ i < 48, f i < R144)
    (hpanel : panel = _root_.Alias29.Radix.encode R144 48 f) :
    padPanel padLoOnes padHiOnes top panel =
      _root_.Alias29.Radix.encode R144 72 (padSlotFn top f) := by
  have hhi : fieldAt 144 panel 47 = f 47 := by
    rw [hpanel, fieldAt_eq 144]
    exact _root_.Alias29.Radix.extract R144 (by unfold R144; decide) 48 f hf 47 (by decide)
  have hlo : padLoOnes * top = _root_.Alias29.Radix.encode R144 4 (fun _ => top) := by
    unfold padLoOnes
    rw [rep144_eq_encode, _root_.Alias29.Radix.encode, sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  have htop20 : padHiOnes * f 47 = _root_.Alias29.Radix.encode R144 20 (fun _ => f 47) := by
    unfold padHiOnes
    rw [rep144_eq_encode, _root_.Alias29.Radix.encode, sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  have h72 : (72 : ℕ) = (4 + 48) + 20 := rfl
  rw [h72, encode_add_R144 (4 + 48) 20, encode_add_R144 4 48]
  have e1 : _root_.Alias29.Radix.encode R144 4 (padSlotFn top f) =
      _root_.Alias29.Radix.encode R144 4 (fun _ => top) := by
    unfold _root_.Alias29.Radix.encode
    refine sum_congr rfl fun j hj => ?_
    have hj4 : j < 4 := mem_range.mp hj
    simp [padSlotFn, hj4]
  have e2 : _root_.Alias29.Radix.encode R144 48 (fun j => padSlotFn top f (4 + j)) =
      _root_.Alias29.Radix.encode R144 48 f := by
    unfold _root_.Alias29.Radix.encode
    refine sum_congr rfl fun j hj => ?_
    have hj48 : j < 48 := mem_range.mp hj
    have hn4 : ¬ (4 + j < 4) := by omega
    have h52 : 4 + j < 52 := by omega
    simp [padSlotFn, hn4, h52]
  have e3 : _root_.Alias29.Radix.encode R144 20 (fun j => padSlotFn top f (4 + 48 + j)) =
      _root_.Alias29.Radix.encode R144 20 (fun _ => f 47) := by
    unfold _root_.Alias29.Radix.encode
    refine sum_congr rfl fun j _ => ?_
    have hn4 : ¬ (4 + 48 + j < 4) := by omega
    have hn52 : ¬ (4 + 48 + j < 52) := by omega
    simp [padSlotFn, hn4, hn52]
  rw [e1, e2, e3, ← hlo, ← hpanel, ← htop20]
  unfold padPanel
  dsimp only
  rw [hhi, Nat.shiftLeft_eq, Nat.shiftLeft_eq,
    show (2 : ℕ) ^ (144 * 4) = R144 ^ 4 by unfold R144; rw [← pow_mul],
    show (2 : ℕ) ^ (144 * 52) = R144 ^ (4 + 48) by unfold R144; rw [← pow_mul]]
  ring

theorem padPanel_fieldAt (top panel : ℕ) (f : ℕ → ℕ)
    (htop : top < R144) (hf : ∀ i < 48, f i < R144)
    (hpanel : panel = _root_.Alias29.Radix.encode R144 48 f)
    {k : ℕ} (hk : k < 72) :
    fieldAt 144 (padPanel padLoOnes padHiOnes top panel) k = padSlotFn top f k := by
  rw [padPanel_eq_encode top panel f hf hpanel, fieldAt_eq 144]
  refine _root_.Alias29.Radix.extract R144 (by unfold R144; decide) 72 (padSlotFn top f) ?_ k hk
  intro j _
  unfold padSlotFn
  split_ifs with h1 h2
  · exact htop
  · exact hf (j - 4) (by omega)
  · exact hf 47 (by decide)

theorem padPanel_pairLane (top panel : ℕ) (f : ℕ → ℕ)
    (htop : top < R144) (hf : ∀ i < 48, f i < R144)
    (hpanel : panel = _root_.Alias29.Radix.encode R144 48 f) :
    pairLane (top, padPanel padLoOnes padHiOnes top panel) 0 = top ∧
      ∀ i < 48, pairLane (top, padPanel padLoOnes padHiOnes top panel) (i + 1) = f i := by
  refine ⟨rfl, fun i hi => ?_⟩
  unfold pairLane
  rw [if_neg (Nat.succ_ne_zero i),
    padPanel_fieldAt top panel f htop hf hpanel (show i + 1 + 3 < 72 by omega)]
  unfold padSlotFn
  have hn4 : ¬ (i + 1 + 3 < 4) := by omega
  have h52 : i + 1 + 3 < 52 := by omega
  rw [if_neg hn4, if_pos h52, show i + 1 + 3 - 4 = i by omega]

theorem padPanel_wf_props (top panel : ℕ) (f : ℕ → ℕ)
    (htop : top < R144)
    (hf0 : f 0 ≤ top)
    (hanti : ∀ i < 47, f (i + 1) ≤ f i)
    (hpanel : panel = _root_.Alias29.Radix.encode R144 48 f) :
    let tp := (top, padPanel padLoOnes padHiOnes top panel)
    (decide (tp.1 < R144) &&
      (List.range 48).all (fun i => decide (pairLane tp (i + 1) ≤ pairLane tp i)) &&
      (List.range 72).all (fun k =>
        decide (fieldAt 144 tp.2 k =
          pairLane tp (if k < 4 then 0 else min 48 (k - 3))))) = true := by
  have hf_le_top : ∀ i < 48, f i ≤ top := by
    intro i hi
    induction i with
    | zero => exact hf0
    | succ i ih => exact (hanti i (by omega)).trans (ih (by omega))
  have hf_lt : ∀ i < 48, f i < R144 := fun i hi => lt_of_le_of_lt (hf_le_top i hi) htop
  obtain ⟨hpl0, hpli⟩ := padPanel_pairLane top panel f htop hf_lt hpanel
  dsimp only
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  refine ⟨⟨htop, ?_⟩, ?_⟩
  · intro i hi
    cases i with
    | zero =>
        rw [hpli 0 (by decide), hpl0]
        exact hf0
    | succ i' =>
        rw [hpli (i' + 1) hi, hpli i' (by omega)]
        exact hanti i' (by omega)
  · intro k hk
    rw [padPanel_fieldAt top panel f htop hf_lt hpanel hk]
    unfold padSlotFn
    by_cases hk4 : k < 4
    · rw [if_pos hk4, if_pos hk4, hpl0]
    · rw [if_neg hk4, if_neg hk4]
      by_cases hk52 : k < 52
      · rw [if_pos hk52, show min 48 (k - 3) = (k - 4) + 1 by omega,
          hpli (k - 4) (by omega)]
      · rw [if_neg hk52, show min 48 (k - 3) = 47 + 1 by omega,
          hpli 47 (by decide)]

/-! ### 3. Shared `(k, x+y, h, w)` Guard Bank with `< 2^76` Top Bound (`C1c.1`) -/

def kdRep (s : Mix.State) : Mix.State :=
  ⟨s.k, s.x + s.y, 0, s.h, s.w⟩

theorem kdRep_count (s : Mix.State) : Mix.count (kdRep s) = Mix.count s := by
  unfold kdRep Mix.count
  dsimp only
  omega

theorem kdRep_supported11 (q : ℕ) (s : Mix.State) :
    supportedB q 11 (kdRep s) = supportedB q 11 s := by
  unfold supportedB
  rw [kdRep_count]
  rfl

theorem guardNumWith_kdRep (q : ℕ) (gBank : NatBank) (s : Mix.State) (r : ℕ) :
    guardNumWith q gBank (kdRep s) r = guardNumWith q gBank s r := by
  unfold guardNumWith kdRep
  dsimp only
  have hn : q - s.k - (s.x + s.y) - 0 - s.h = q - s.k - s.x - s.y - s.h := by omega
  rw [hn]

theorem guardDen_kdRep (q : ℕ) (s : Mix.State) :
    guardDen q (kdRep s) = guardDen q s := by
  unfold guardDen kdRep
  dsimp only
  have hn : q - s.k - (s.x + s.y) - 0 - s.h = q - s.k - s.x - s.y - s.h := by omega
  rw [hn]

def checkGuardFeeAntitone (q : ℕ) (gBank : NatBank) : Bool :=
  (List.range (min q 8 + 1)).all fun k =>
    (List.range 5).all fun t =>
      (List.range 48).all fun r =>
        decide (gBank.get (guardIdx k t (r + 1)) ≤ gBank.get (guardIdx k t r))

private theorem zipWith_map_mul_sum_le {α : Type} (f₁ f₂ : α → ℕ) :
    ∀ (ws : List ℕ) (ts : List α),
      (∀ t ∈ ts, f₁ t ≤ f₂ t) →
      (List.zipWith (· * ·) ws (ts.map f₁)).sum ≤
        (List.zipWith (· * ·) ws (ts.map f₂)).sum
  | [], _, _ => le_rfl
  | _, [], _ => by simp
  | w :: ws, t :: ts, h => by
      simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons]
      exact Nat.add_le_add
        (Nat.mul_le_mul_left w (h t (List.mem_cons.mpr (Or.inl rfl))))
        (zipWith_map_mul_sum_le f₁ f₂ ws ts fun t' ht' =>
          h t' (List.mem_cons.mpr (Or.inr ht')))

theorem guardNumWith_antitone {q : ℕ} {gBank : NatBank}
    (hanti : checkGuardFeeAntitone q gBank = true)
    {s : Mix.State} (hk : s.k ≤ min q 8) {r : ℕ} (hr : r < 48) :
    guardNumWith q gBank s (r + 1) ≤ guardNumWith q gBank s r := by
  unfold checkGuardFeeAntitone at hanti
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hanti
  unfold guardNumWith
  refine zipWith_map_mul_sum_le _ _ _ _ fun t ht => ?_
  exact hanti s.k (by omega) t (List.mem_range.mp ht) r hr

def kdGuardLeaf (q capN : ℕ) (sBank gBank : NatBank) (idx : ℕ) : ℕ × ℕ :=
  if idx ≥ numStates capN then (0, 0) else
  let cs := getState sBank idx
  if decide (cs.y ≠ 0) || !supportedB q 11 cs then (0, 0) else
  let n := q - cs.k - cs.x - cs.h
  let dist := arrivals cs.h cs.w (n - cs.w)
  let den := (1 <<< 204) * 79872 ^ (n + cs.h)
  let lane (r : ℕ) : ℕ :=
    ceilDiv ((List.zipWith (· * ·) dist
      ((List.range 5).map fun t => gBank.get (guardIdx cs.k t r))).sum) den
  let top := lane 0
  let panel := packPanel48 (fun i => lane (i + 1)) 48
  (top, padPanel padLoOnes padHiOnes top panel)

def buildKDGuardBank (q capN : ℕ) (sBank gBank : NatBank) : PairBank :=
  PairBank.build (kdGuardLeaf q capN sBank gBank) (stateBankDepth capN) 0 1

def checkKDGuardTop76 (capN : ℕ) (kdBank : PairBank) : Bool :=
  checkRange 0 (numStates capN) fun idx => decide ((kdBank.get idx).1 < (1 <<< 76))

def guardFromKDLeaf (q capN : ℕ) (sBank : NatBank) (kdBank : PairBank) (idx : ℕ) : ℕ × ℕ :=
  if idx ≥ numStates capN then (0, 0) else
  let s := getState sBank idx
  if !supportedB q 11 s then (0, 0) else
  kdBank.get (fastRank capN (kdRep s))

def buildGuardBankFromKD (q capN : ℕ) (sBank : NatBank) (kdBank : PairBank) : PairBank :=
  PairBank.build (guardFromKDLeaf q capN sBank kdBank) (stateBankDepth capN) 0 1

private theorem numStates_le_depth {capN : ℕ} (h9 : capN ≤ 9) :
    numStates capN ≤ 2 ^ stateBankDepth capN := by
  have hc : capN = 0 ∨ capN = 1 ∨ capN = 2 ∨ capN = 3 ∨ capN = 4 ∨
      capN = 5 ∨ capN = 6 ∨ capN = 7 ∨ capN = 8 ∨ capN = 9 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (unfold numStates stateBankDepth; decide)

theorem guardBank_wf76_and_ok {q capN : ℕ} {sBank gBank : NatBank} {kdBank b11 : PairBank}
    (hcap : capN = min q 9)
    (hinv : checkRankInv capN sBank = true)
    (hanti : checkGuardFeeAntitone q gBank = true)
    (hkd : kdBank = buildKDGuardBank q capN sBank gBank)
    (htop76 : checkKDGuardTop76 capN kdBank = true)
    (hb11 : b11 = buildGuardBankFromKD q capN sBank kdBank) :
    checkRange 0 (numStates capN) (checkWellFormedAt q sBank 11 b11) = true ∧
      checkRange 0 (numStates capN) (checkGuardAt q sBank gBank b11) = true := by
  have hdepth : numStates capN ≤ 2 ^ stateBankDepth capN := numStates_le_depth (by omega)
  have hmain : ∀ rnk < numStates capN,
      checkWellFormedAt q sBank 11 b11 rnk = true ∧
        checkGuardAt q sBank gBank b11 rnk = true := by
    intro rnk hrnk
    set s := getState sBank rnk
    unfold checkWellFormedAt checkGuardAt
    dsimp only
    change (if supportedB q 11 s then _ else true) = true ∧
      (if supportedB q 11 s then _ else true) = true
    by_cases hsb : supportedB q 11 s = true
    · rw [if_pos hsb, if_pos hsb]
      have hs : Supported q 11 s := (supportedB_iff q 11 s).mp hsb
      have hcnt_rep : Mix.count (kdRep s) ≤ capN := by
        rw [kdRep_count]; exact hcap ▸ hs.count_le
      obtain ⟨hrep_lt, hrep_st⟩ := rank_state_inv hinv hcnt_rep
      set rRep := Mix.rank capN (kdRep s)
      have hb11_get : b11.get rnk = kdBank.get rRep := by
        rw [hb11, buildGuardBankFromKD,
          PairBank.build_get _ _ 0 1 rnk (lt_of_lt_of_le hrnk hdepth),
          Nat.zero_add, Nat.mul_one]
        unfold guardFromKDLeaf
        have hnge : ¬ (rnk ≥ numStates capN) := by omega
        rw [if_neg hnge]
        change (if !supportedB q 11 s then (0, 0) else kdBank.get (fastRank capN (kdRep s))) = _
        rw [hsb, fastRank_eq]
        rfl
      have hkd_get : kdBank.get rRep =
          (let lane (r : ℕ) := ceilDiv (guardNumWith q gBank s r) (guardDen q s)
           (lane 0, padPanel padLoOnes padHiOnes (lane 0)
             (packPanel48 (fun i => lane (i + 1)) 48))) := by
        rw [hkd, buildKDGuardBank,
          PairBank.build_get _ _ 0 1 rRep (lt_of_lt_of_le hrep_lt hdepth),
          Nat.zero_add, Nat.mul_one]
        unfold kdGuardLeaf
        have hnge : ¬ (rRep ≥ numStates capN) := by omega
        rw [if_neg hnge, hrep_st]
        have hy0 : decide ((kdRep s).y ≠ 0) = false := by simp [kdRep]
        have hsb_rep : supportedB q 11 (kdRep s) = true := by rwa [kdRep_supported11]
        rw [hy0, hsb_rep]
        dsimp only [Bool.false_or, Bool.not_true, ite_false]
        have hlane_eq : ∀ r,
            ceilDiv ((List.zipWith (· * ·)
              (arrivals (kdRep s).h (kdRep s).w
                (q - (kdRep s).k - (kdRep s).x - (kdRep s).h - (kdRep s).w))
              ((List.range 5).map fun t => gBank.get (guardIdx (kdRep s).k t r))).sum)
              ((1 <<< 204) * 79872 ^
                (q - (kdRep s).k - (kdRep s).x - (kdRep s).h + (kdRep s).h)) =
            ceilDiv (guardNumWith q gBank s r) (guardDen q s) := by
          intro r
          rw [← guardNumWith_kdRep q gBank s r, ← guardDen_kdRep q s]
          unfold guardNumWith guardDen kdRep
          dsimp only
          have hn : q - s.k - (s.x + s.y) - 0 - s.h = q - s.k - (s.x + s.y) - s.h := by omega
          rw [hn]
        simp only [hlane_eq]
      have htop_lt76 : (kdBank.get rRep).1 < 1 <<< 76 := by
        have ht := checkRange_zero htop76 hrep_lt
        simpa only [decide_eq_true_eq] using ht
      have h76_lt144 : (1 <<< 76 : ℕ) < R144 := by unfold R144; decide
      set lane : ℕ → ℕ := fun r => ceilDiv (guardNumWith q gBank s r) (guardDen q s)
      have htop_lt144 : lane 0 < R144 := by
        have heq1 : (kdBank.get rRep).1 = lane 0 := congrArg Prod.fst hkd_get
        rw [← heq1]
        exact lt_trans htop_lt76 h76_lt144
      have hk_le : s.k ≤ min q 8 := by
        unfold supportedB at hsb
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hsb
        omega
      have hlane_anti : ∀ r < 48, lane (r + 1) ≤ lane r := fun r hr =>
        ceilDiv_mono_left (guardNumWith_antitone hanti hk_le hr)
      have htp_eq : b11.get rnk =
          (lane 0, padPanel padLoOnes padHiOnes (lane 0)
            (packPanel48 (fun i => lane (i + 1)) 48)) := hb11_get.trans hkd_get
      rw [htp_eq]
      refine ⟨padPanel_wf_props (lane 0) _ (fun i => lane (i + 1)) htop_lt144
        (hlane_anti 0 (by decide)) (fun i hi => hlane_anti (i + 1) (by omega))
        (packPanel48_eq_encode _ 48), ?_⟩
      have hf_le : ∀ i < 48, lane (i + 1) < R144 := by
        intro i hi
        have hle : ∀ r ≤ 48, lane r ≤ lane 0 := by
          intro r hr
          induction r with
          | zero => exact le_rfl
          | succ r ih => exact (hlane_anti r (by omega)).trans (ih (by omega))
        exact lt_of_le_of_lt (hle (i + 1) (by omega)) htop_lt144
      obtain ⟨hpl0, hpli⟩ := padPanel_pairLane (lane 0) _ (fun i => lane (i + 1))
        htop_lt144 hf_le (packPanel48_eq_encode _ 48)
      rw [List.all_eq_true]
      intro r hr
      rw [decide_eq_true_eq]
      have hr49 : r < 49 := List.mem_range.mp hr
      have hden_pos : 0 < guardDen q s := by
        unfold guardDen
        exact Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
      cases r with
      | zero =>
          rw [hpl0]
          exact le_ceilDiv_mul hden_pos
      | succ i =>
          rw [hpli i (by omega)]
          exact le_ceilDiv_mul hden_pos
    · have hnsb : supportedB q 11 s = false := Bool.eq_false_iff.mpr hsb
      rw [hnsb]
      exact ⟨rfl, rfl⟩
  exact ⟨checkRange_of_forall fun r hr => (hmain r hr).1,
    checkRange_of_forall fun r hr => (hmain r hr).2⟩

/-! ### 4. Sentinel-Guarded Single-Pass Rounded-Step Certificate (`C1c.2`) and `C1a` Congruence -/

theorem cl_step_le (r : ℕ) (d : ℤ) : cl r d ≤ cl (r + 1) d := by
  cases r with
  | zero => rw [cl_zero]; exact Nat.zero_le _
  | succ i =>
      unfold cl
      rw [if_neg (Nat.succ_ne_zero i), if_neg (Nat.succ_ne_zero (i + 1))]
      omega

theorem readBankLane_antitone {capN : ℕ} {b : PairBank} {ns : Mix.State}
    (hanti : ∀ r < 48, readBankLane capN b ns (r + 1) ≤ readBankLane capN b ns r)
    {r₁ r₂ : ℕ} (hle : r₁ ≤ r₂) (h48 : r₂ ≤ 48) :
    readBankLane capN b ns r₂ ≤ readBankLane capN b ns r₁ := by
  induction r₂, hle using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact (hanti m (by omega)).trans (ih (by omega))

theorem shiftsLaneSum_antitone (capN : ℕ) (b : PairBank) (ns : Mix.State)
    (hanti : ∀ r < 48, readBankLane capN b ns (r + 1) ≤ readBankLane capN b ns r)
    (shift : ℕ) (shifts : List (ℕ × ℕ)) {r : ℕ} (hr : r < 48) :
    shiftsLaneSum capN b ns (r + 1) shift shifts ≤
      shiftsLaneSum capN b ns r shift shifts := by
  induction shifts with
  | nil => exact le_rfl
  | cons p rest ih =>
      simp only [shiftsLaneSum]
      exact Nat.add_le_add
        (Nat.mul_le_mul_left p.2
          (readBankLane_antitone hanti (cl_step_le r _) (cl_le (r + 1) _)))
        ih

theorem edgesLaneSum_antitone {q capN : ℕ} {sBank : NatBank} {bankAt : ℕ → PairBank}
    (hcap : capN = min q 9) (hinv : checkRankInv capN sBank = true)
    (hwf : ∀ j ≤ 11, checkRange 0 (numStates capN)
      (checkWellFormedAt q sBank j (bankAt j)) = true)
    {j : ℕ} (hj : j < 11) (s : Mix.State) (m older shift : ℕ)
    (es : List CompactEdge)
    (hes : ∀ e ∈ es, Supported q (j + 1) (nextStateKXY s.k s.x s.y m older e) ∧
      ∀ p ∈ e.shifts, p.1 < 20)
    {r : ℕ} (hr : r < 48) :
    edgesLaneSum capN (bankAt (j + 1)) s m older (r + 1) shift es ≤
      edgesLaneSum capN (bankAt (j + 1)) s m older r shift es := by
  induction es with
  | nil => exact le_rfl
  | cons e rest ih =>
      have he := hes e (List.mem_cons.mpr (Or.inl rfl))
      have hrest := fun e' he' => hes e' (List.mem_cons.mpr (Or.inr he'))
      have wf := bank_wellFormed hcap hinv hwf (by omega : j + 1 ≤ 11) he.1
      simp only [edgesLaneSum]
      exact Nat.add_le_add
        (Nat.add_le_add le_rfl (shiftsLaneSum_antitone capN _ _ wf.2.1 shift e.shifts hr))
        (ih hrest)

theorem termsLaneSum_antitone {q capN : ℕ} {sBank : NatBank} {eBank : EdgeBank}
    {bankAt : ℕ → PairBank} (hcap : capN = min q 9) (hinv : checkRankInv capN sBank = true)
    (hwf : ∀ j ≤ 11, checkRange 0 (numStates capN)
      (checkWellFormedAt q sBank j (bankAt j)) = true)
    {j : ℕ} (hj : j < 11) (sh : ℕ) (s : Mix.State) (tms : List RawTerm)
    (htms : ∀ tm ∈ tms, tm.2.2.2.1 ≤ 4 ∧
      ∀ e ∈ eBank.get (groupIdx sh tm.2.1 s.k tm.1),
        Supported q (j + 1) (nextStateKXY s.k s.x s.y tm.1 tm.2.2.1 e) ∧
        ∀ p ∈ e.shifts, p.1 < 20)
    {r : ℕ} (hr : r < 48) :
    termsLaneSum capN eBank (bankAt (j + 1)) sh s (r + 1) tms ≤
      termsLaneSum capN eBank (bankAt (j + 1)) sh s r tms := by
  induction tms with
  | nil => exact le_rfl
  | cons tm rest ih =>
      have htm := htms tm (List.mem_cons.mpr (Or.inl rfl))
      have hrest := fun tm' h' => htms tm' (List.mem_cons.mpr (Or.inr h'))
      simp only [termsLaneSum]
      exact Nat.add_le_add
        (Nat.mul_le_mul_left tm.2.2.2.2
          (edgesLaneSum_antitone hcap hinv hwf hj s tm.1 tm.2.2.1 tm.2.2.2.1 _ htm.2 hr))
        (ih hrest)

def roundStepPair (ap : ℕ × ℕ) : ℕ × ℕ :=
  let outTop := (ap.1 + (1 <<< 68) - 1) >>> 68
  let outPanel := ((ap.2 + round68) >>> 68) &&& outPanelMask
  (outTop, padPanel padLoOnes padHiOnes outTop outPanel)

theorem roundStepPair_ne_sentinel10 (ap : ℕ × ℕ) : roundStepPair ap ≠ (1, 0) := by
  unfold roundStepPair padPanel
  intro h
  have h1 : (ap.1 + (1 <<< 68) - 1) >>> 68 = 1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  dsimp only at h2
  rw [h1] at h2
  have hpos : 0 < padLoOnes := by unfold padLoOnes rep144 R144; decide
  omega

def PairBank.noSentinel10 : PairBank → Bool
  | .empty => true
  | .zero t p => !(t == 1 && p == 0)
  | .bit l r => l.noSentinel10 && r.noSentinel10

theorem PairBank.get_ne_sentinel10 :
    ∀ {b : PairBank}, b.noSentinel10 = true → ∀ n : ℕ, b.get n ≠ (1, 0)
  | .empty, _, _ => by simp [PairBank.get]
  | .zero t p, h, _ => by
      simp only [PairBank.noSentinel10, PairBank.get] at h ⊢
      rintro ⟨rfl, rfl⟩
      simp at h
  | .bit l r, h, n => by
      simp only [PairBank.noSentinel10, Bool.and_eq_true] at h
      simp only [PairBank.get]
      split_ifs
      · exact PairBank.get_ne_sentinel10 h.1 (n / 2)
      · exact PairBank.get_ne_sentinel10 h.2 (n / 2)

def checkedStepLeaf (q u capN shiftMask3 : ℕ)
    (rad : ℕ → ℕ → ℕ → ℕ) (quota : ℕ → List (ℕ × ℕ × ℕ))
    (sBank : NatBank) (j : ℕ) (cBank : PairBank) (idx : ℕ) : ℕ × ℕ :=
  if idx ≥ numStates capN then (0, 0) else
  let s := getState sBank idx
  if !supportedB q j s then (0, 0) else
  let ro := rawOffers q u rad quota j s
  let t := termsAccFastR capN j cBank s ro.2
  let ap := (ro.1 + t.1, ro.1 * panelOnes + t.2)
  if ro.2.all (checkTermFastOk q capN shiftMask3 j s) &&
     decide (ap.1 + ((1 <<< 68) - 1) < R144) then
    roundStepPair ap
  else (1, 0)

private theorem empty_wf_range (q capN : ℕ) (sBank : NatBank) (j : ℕ) :
    checkRange 0 (numStates capN) (checkWellFormedAt q sBank j .empty) = true := by
  refine checkRange_of_forall fun rnk _ => ?_
  unfold checkWellFormedAt
  dsimp only [PairBank.get]
  split_ifs
  · decide
  · rfl

private theorem mul_panelOnes_eq_encode (c : ℕ) :
    c * panelOnes = _root_.Alias29.Radix.encode R144 48 (fun _ => c) := by
  unfold panelOnes
  rw [rep144_eq_encode, _root_.Alias29.Radix.encode, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

private theorem outPanel_eq_ceilVector (x : ℕ) :
    (((x + round68) >>> 68) &&& outPanelMask) = _root_.Alias29.Radix.ceilVector 144 48 68 x := by
  have hr : round68 = _root_.Alias29.Radix.encode (2 ^ 144) 48 (fun _ => 2 ^ 68 - 1) := by
    unfold round68
    rw [mul_panelOnes_eq_encode]
    rfl
  have hm : outPanelMask = _root_.Alias29.Radix.mask 144 48 68 := by
    unfold outPanelMask _root_.Alias29.Radix.mask
    rw [mul_panelOnes_eq_encode]
    rfl
  unfold _root_.Alias29.Radix.ceilVector _root_.Alias29.Radix.rescale
  rw [hr, hm]

private theorem outPanel_lt_pow48 (x : ℕ) :
    (((x + round68) >>> 68) &&& outPanelMask) < R144 ^ 48 := by
  set outP := ((x + round68) >>> 68) &&& outPanelMask
  have hm : outPanelMask < 2 ^ (144 * 48) := by
    unfold outPanelMask panelOnes rep144 R144; decide
  have h1 : outP &&& (2 ^ (144 * 48) - 1) = outP := by
    dsimp only [outP]
    rw [Nat.and_assoc, show outPanelMask &&& (2 ^ (144 * 48) - 1) = outPanelMask from by
      rw [Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_eq_of_lt hm]
  rw [Nat.and_two_pow_sub_one_eq_mod] at h1
  have hp : 2 ^ (144 * 48) = R144 ^ 48 := by unfold R144; rw [← pow_mul]
  rw [← h1, ← hp]
  exact Nat.mod_lt _ (by unfold R144; positivity)

theorem checkedStepBank_wf_and_step
    {q u capN shiftMask3 : ℕ}
    {rad : ℕ → ℕ → ℕ → ℕ} {quota : ℕ → List (ℕ × ℕ × ℕ)}
    {sBank : NatBank} {eBank : EdgeBank}
    {j : ℕ} (hj : j < 11) {cBank cur next : PairBank}
    (hcap : capN = min q 9)
    (hinv : checkRankInv capN sBank = true)
    (hnwf : checkRange 0 (numStates capN) (checkWellFormedAt q sBank (j + 1) next) = true)
    (hcBank : cBank = buildContractBank q u capN shiftMask3 j sBank eBank panelOnes panelMask next)
    (hcMeta : checkRange 0 (3 * numStates capN) (checkContractMeta q u capN j sBank eBank) = true)
    (hns : cur.noSentinel10 = true)
    (hcur : cur = PairBank.build
      (checkedStepLeaf q u capN shiftMask3 rad quota sBank j cBank)
      (stateBankDepth capN) 0 1) :
    checkRange 0 (numStates capN) (checkWellFormedAt q sBank j cur) = true ∧
      checkRange 0 (numStates capN)
        (checkStepAt q u capN rad quota sBank eBank panelOnes panelMask j cur next) = true := by
  let bankAt : ℕ → PairBank := fun j' => if j' = j + 1 then next else .empty
  have hbank_next : bankAt (j + 1) = next := if_pos rfl
  have hwf_all : ∀ j' ≤ 11,
      checkRange 0 (numStates capN) (checkWellFormedAt q sBank j' (bankAt j')) = true := by
    intro j' _
    dsimp only [bankAt]
    by_cases hjeq : j' = j + 1
    · rw [if_pos hjeq]; exact hnwf
    · rw [if_neg hjeq]; exact empty_wf_range q capN sBank j'
  have hdepth : numStates capN ≤ 2 ^ stateBankDepth capN := numStates_le_depth (by omega)
  have hmain : ∀ rnk < numStates capN,
      checkWellFormedAt q sBank j cur rnk = true ∧
        checkStepFast q u capN shiftMask3 rad quota sBank panelOnes j cBank cur rnk = true := by
    intro rnk hrnk
    set s := getState sBank rnk
    unfold checkWellFormedAt checkStepFast
    dsimp only
    change (if supportedB q j s then _ else true) = true ∧
      (if supportedB q j s then _ else true) = true
    by_cases hsb : supportedB q j s = true
    · rw [if_pos hsb, if_pos hsb]
      have hcur_get : cur.get rnk =
          checkedStepLeaf q u capN shiftMask3 rad quota sBank j cBank rnk := by
        rw [hcur, PairBank.build_get _ _ 0 1 rnk (lt_of_lt_of_le hrnk hdepth),
          Nat.zero_add, Nat.mul_one]
      have hne10 : cur.get rnk ≠ (1, 0) := PairBank.get_ne_sentinel10 hns rnk
      rw [hcur_get] at hne10
      unfold checkedStepLeaf at hcur_get hne10
      have hnge : ¬ (rnk ≥ numStates capN) := by omega
      rw [if_neg hnge] at hcur_get hne10
      change (if !supportedB q j s then (0, 0) else _) = _ at hcur_get
      change (if !supportedB q j s then (0, 0) else _) ≠ (1, 0) at hne10
      rw [hsb] at hcur_get hne10
      dsimp only [Bool.not_true, ite_false] at hcur_get hne10
      rw [termsAccFastR_eq] at hcur_get hne10
      set ro := rawOffers q u rad quota j s
      set ap := stepAccFast q u capN rad quota panelOnes j cBank s
      change (if ro.2.all (checkTermFastOk q capN shiftMask3 j s) &&
          decide (ap.1 + ((1 <<< 68) - 1) < R144) then roundStepPair ap else (1, 0)) ≠ (1, 0)
        at hne10
      change cur.get rnk =
        (if ro.2.all (checkTermFastOk q capN shiftMask3 j s) &&
          decide (ap.1 + ((1 <<< 68) - 1) < R144) then roundStepPair ap else (1, 0))
        at hcur_get
      have hcond : (ro.2.all (checkTermFastOk q capN shiftMask3 j s) &&
          decide (ap.1 + ((1 <<< 68) - 1) < R144)) = true := by
        cases hc : (ro.2.all (checkTermFastOk q capN shiftMask3 j s) &&
            decide (ap.1 + ((1 <<< 68) - 1) < R144))
        · rw [hc] at hne10; exact False.elim (hne10 rfl)
        · rfl
      rw [hcond, if_pos rfl] at hcur_get
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨hwt_fast, hap_round_lt⟩ := hcond
      have hterms_eq : termsAccFast capN j cBank s ro.2 =
          termsAcc capN eBank next panelOnes panelMask (shapeOf u j) s ro.2 :=
        termsAccFast_eq_termsAcc q u capN shiftMask3 j sBank eBank panelOnes panelMask
          cBank next hinv hcBank s ro.2 hwt_fast
      have hap_eq : ap = stepAcc q u capN rad quota eBank panelOnes panelMask j next s := by
        dsimp only [ap, stepAccFast, stepAcc]
        rw [hterms_eq]
      have htms : ∀ tm ∈ ro.2, tm.2.2.2.1 ≤ 4 ∧
          ∀ e ∈ eBank.get (groupIdx (shapeOf u j) tm.2.1 s.k tm.1),
            Supported q (j + 1) (nextStateKXY s.k s.x s.y tm.1 tm.2.2.1 e) ∧
            ∀ p ∈ e.shifts, p.1 < 20 := by
        rw [List.all_eq_true] at hwt_fast
        intro tm htm
        have hok := hwt_fast tm htm
        unfold checkTermFastOk at hok
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        obtain ⟨⟨hact, hshB⟩, _⟩ := hok
        refine ⟨(activeShiftB_bounds hshB).2, ?_⟩
        have hcm := checkContractMeta_at q u capN j sBank eBank hinv hcMeta
          s.k s.x s.y tm.1 tm.2.1 tm.2.2.1 hact
        rw [List.all_eq_true] at hcm
        intro e he
        have hee := hcm e he
        simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hee
        exact ⟨(supportedB_iff _ _ _).mp hee.1, hee.2⟩
      have hap_lt : ap.1 < R144 := lt_of_le_of_lt (Nat.le_add_right _ _) hap_round_lt
      have hap_sum_lt :
          ro.1 + (termsAcc capN eBank next panelOnes panelMask (shapeOf u j) s ro.2).1 < R144 := by
        have h1 : ap.1 =
            ro.1 + (termsAcc capN eBank next panelOnes panelMask (shapeOf u j) s ro.2).1 :=
          congrArg Prod.fst hap_eq
        omega
      have hro_lt : ro.1 < R144 := lt_of_le_of_lt (Nat.le_add_right _ _) hap_sum_lt
      have hterms_top_lt :
          (termsAcc capN eBank (bankAt (j + 1)) panelOnes panelMask (shapeOf u j) s ro.2).1 < R144 := by
        rw [hbank_next]
        exact lt_of_le_of_lt (Nat.le_add_left _ _) hap_sum_lt
      have ht_unp : ∀ i < 48,
          _root_.Alias29.Radix.unpack R144
            (termsAcc capN eBank next panelOnes panelMask (shapeOf u j) s ro.2).2 i =
            termsLaneSum capN eBank next (shapeOf u j) s (i + 1) ro.2 ∧
          termsLaneSum capN eBank next (shapeOf u j) s (i + 1) ro.2 ≤
            (termsAcc capN eBank next panelOnes panelMask (shapeOf u j) s ro.2).1 := by
        have ht_raw := termsAcc_unpack hcap hinv hwf_all hj (shapeOf u j) s ro.2
          (by rwa [hbank_next]) hterms_top_lt
        simpa only [hbank_next] using ht_raw
      have hunp : ∀ i < 48,
          _root_.Alias29.Radix.unpack R144 ap.2 i =
            ro.1 + termsLaneSum capN eBank next (shapeOf u j) s (i + 1) ro.2 ∧
          ro.1 + termsLaneSum capN eBank next (shapeOf u j) s (i + 1) ro.2 ≤ ap.1 := by
        have hunp_step := unpack_add_bounded (unpack_const_bounded ro.1 hro_lt) ht_unp hap_sum_lt
        have hap1 : ap.1 =
            ro.1 + (termsAcc capN eBank next panelOnes panelMask (shapeOf u j) s ro.2).1 :=
          congrArg Prod.fst hap_eq
        have hap2 : ap.2 = ro.1 * panelOnes +
            (termsAcc capN eBank next panelOnes panelMask (shapeOf u j) s ro.2).2 :=
          congrArg Prod.snd hap_eq
        intro i hi
        rw [hap2, hap1]
        exact hunp_step i hi
      set outTop := (ap.1 + (1 <<< 68) - 1) >>> 68
      set outPanel := ((ap.2 + round68) >>> 68) &&& outPanelMask
      have houtTop_eq : outTop = ceilDiv ap.1 (2 ^ 68) := by
        dsimp only [outTop, ceilDiv]
        rw [Nat.shiftRight_eq_div_pow, show (1 <<< 68 : ℕ) = 2 ^ 68 by decide]
      have houtTop_lt : outTop < R144 := by
        rw [houtTop_eq]
        unfold ceilDiv
        have h68 : (1 <<< 68 : ℕ) = 2 ^ 68 := by decide
        have hlt' : ap.1 + 2 ^ 68 - 1 < R144 := by omega
        exact lt_of_le_of_lt (Nat.div_le_self _ _) hlt'
      have houtPanel_unp : ∀ i < 48,
          _root_.Alias29.Radix.unpack R144 outPanel i =
            ceilDiv (_root_.Alias29.Radix.unpack R144 ap.2 i) (2 ^ 68) := by
        intro i hi
        dsimp only [outPanel]
        rw [outPanel_eq_ceilVector,
          _root_.Alias29.Radix.ceilAt 144 48 68 ap.2 i (by decide) hi]
        · unfold ceilDiv
          congr 1
          omega
        · intro k hk
          have hk48 : k < 48 := lt_of_le_of_lt hk hi
          have hle_ap : _root_.Alias29.Radix.unpack R144 ap.2 k ≤ ap.1 := by
            rw [(hunp k hk48).1]
            exact (hunp k hk48).2
          have h68 : (1 <<< 68 : ℕ) = 2 ^ 68 := by decide
          change _root_.Alias29.Radix.unpack R144 ap.2 k + (2 ^ 68 - 1) < R144
          omega
      have hf0_le : _root_.Alias29.Radix.unpack R144 outPanel 0 ≤ outTop := by
        rw [houtPanel_unp 0 (by decide), houtTop_eq]
        refine ceilDiv_mono_left ?_
        rw [(hunp 0 (by decide)).1]
        exact (hunp 0 (by decide)).2
      have hf_anti : ∀ i < 47,
          _root_.Alias29.Radix.unpack R144 outPanel (i + 1) ≤
            _root_.Alias29.Radix.unpack R144 outPanel i := by
        intro i hi
        rw [houtPanel_unp (i + 1) (by omega), houtPanel_unp i (by omega),
          (hunp (i + 1) (by omega)).1, (hunp i (by omega)).1]
        refine ceilDiv_mono_left (Nat.add_le_add_left ?_ ro.1)
        have hant := termsLaneSum_antitone hcap hinv hwf_all hj (shapeOf u j) s ro.2
          (by rwa [hbank_next]) (show i + 1 < 48 by omega)
        simpa only [hbank_next] using hant
      have hpanel_enc : outPanel =
          _root_.Alias29.Radix.encode R144 48 (_root_.Alias29.Radix.unpack R144 outPanel) :=
        (encode_unpack_R144_48 (outPanel_lt_pow48 ap.2)).symm
      have hcur_pair : cur.get rnk = (outTop, padPanel padLoOnes padHiOnes outTop outPanel) :=
        hcur_get
      rw [hcur_pair]
      refine ⟨padPanel_wf_props outTop outPanel _ houtTop_lt hf0_le hf_anti hpanel_enc, ?_⟩
      have hf_lt : ∀ i < 48, _root_.Alias29.Radix.unpack R144 outPanel i < R144 := by
        intro i hi
        have hle_0 : ∀ k < 48,
            _root_.Alias29.Radix.unpack R144 outPanel k ≤
              _root_.Alias29.Radix.unpack R144 outPanel 0 := by
          intro k hk
          induction k with
          | zero => exact le_rfl
          | succ k ih => exact (hf_anti k (by omega)).trans (ih (by omega))
        exact lt_of_le_of_lt ((hle_0 i hi).trans hf0_le) houtTop_lt
      obtain ⟨hpl0, hpli⟩ := padPanel_pairLane outTop outPanel _ houtTop_lt hf_lt hpanel_enc
      dsimp only
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq]
      have hwt_bool : ro.2.all (checkTermFastOk q capN shiftMask3 j s) = true := hwt_fast
      refine ⟨⟨⟨hwt_bool, hap_lt⟩, ?_⟩, ?_⟩
      · rw [hpl0, houtTop_eq, Nat.mul_comm]
        exact le_ceilDiv_mul (by decide : 0 < 2 ^ 68)
      · intro i hi
        rw [hpli i hi, houtPanel_unp i hi, fieldAt_eq 144, Nat.mul_comm]
        exact le_ceilDiv_mul (by decide : 0 < 2 ^ 68)
    · have hnsb : supportedB q j s = false := Bool.eq_false_iff.mpr hsb
      rw [hnsb]
      exact ⟨rfl, rfl⟩
  have hwf_j : checkRange 0 (numStates capN) (checkWellFormedAt q sBank j cur) = true :=
    checkRange_of_forall fun r hr => (hmain r hr).1
  have hfast_j : checkRange 0 (numStates capN)
      (checkStepFast q u capN shiftMask3 rad quota sBank panelOnes j cBank cur) = true :=
    checkRange_of_forall fun r hr => (hmain r hr).2
  exact ⟨hwf_j, checkStepFast_to_checkStep q u capN shiftMask3 rad quota sBank eBank j
    cBank cur next hinv hcBank hcMeta hfast_j⟩

/-! ### 5. Width-Invariance Congruence (`C1a`: `j ∈ {5..10}` across `u = 16` and `u = 32`) -/

def checkRadEqAtBlock (q : ℕ) (rad₁ rad₂ : ℕ → ℕ → ℕ → ℕ) (j : ℕ) : Bool :=
  (List.range (min q 8 + 1)).all fun k =>
    (List.range (q + 1)).all fun m =>
      decide (rad₁ j k m = rad₂ j k m)

theorem rawOffers_congr_high {q u₁ u₂ j : ℕ}
    {rad₁ rad₂ : ℕ → ℕ → ℕ → ℕ}
    {quota₁ quota₂ : ℕ → List (ℕ × ℕ × ℕ)}
    (hj5 : 5 ≤ j)
    (hrad : checkRadEqAtBlock q rad₁ rad₂ j = true)
    {s : Mix.State} (hs : supportedB q j s = true) :
    rawOffers q u₁ rad₁ quota₁ j s = rawOffers q u₂ rad₂ quota₂ j s := by
  have ha1 : alphaOf u₁ j = (1, 1) := by unfold alphaOf; split_ifs <;> omega
  have ha2 : alphaOf u₂ j = (1, 1) := by unfold alphaOf; split_ifs <;> omega
  have hsel : selectionNum u₁ j (q - s.k - s.x - s.y - s.h) s.w =
      selectionNum u₂ j (q - s.k - s.x - s.y - s.h) s.w := by
    unfold selectionNum; rw [ha1, ha2]
  have hj3 : j ≠ 3 := by omega
  have hk_le : s.k ≤ min q 8 ∧ Mix.count s ≤ min q 9 := by
    unfold supportedB at hs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
    omega
  have hcnt : s.k + s.x + s.y + s.h + s.w ≤ q := by
    unfold Mix.count at hk_le; omega
  unfold checkRadEqAtBlock at hrad
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hrad
  have hrad_at : ∀ m ≤ q, rad₁ j s.k m = rad₂ j s.k m := fun m hm =>
    hrad s.k (by omega) m (by omega)
  have hlen : ∀ (r a b : ℕ) (p : List ℕ), (polyPow r a b p).length = p.length + r := by
    intro r a b
    induction r with
    | zero => intro p; simp [polyPow]
    | succ r ih =>
        intro p
        change (polyStep a b (polyPow r a b p)).length = p.length + (r + 1)
        unfold polyStep
        simp [ih p]
        omega
  have hsel_len : (selectionNum u₁ j (q - s.k - s.x - s.y - s.h) s.w).1.length =
      (q - s.k - s.x - s.y - s.h) + 1 := by
    unfold selectionNum
    rw [hlen, hlen]
    have hw_le : s.w ≤ q - s.k - s.x - s.y - s.h := by omega
    simp; omega
  unfold rawOffers
  simp only [hsel, ha1, ha2, if_neg hj3]
  set selList := (selectionNum u₂ j (q - s.k - s.x - s.y - s.h) s.w).1
  have hfold : ∀ (xs : List ℕ) (st : ℕ × ℕ × List RawTerm),
      st.1 + xs.length ≤ (q - s.k - s.x - s.y - s.h) + 1 →
      xs.foldl (fun (st : ℕ × ℕ × List RawTerm) z =>
        let t := st.1; let dropAcc := st.2.1; let acc := st.2.2
        if z = 0 then (t + 1, dropAcc, acc)
        else
          let inner := (List.range (s.h + 1)).foldl (fun (da : ℕ × List RawTerm) l =>
            let m := t + l; let rem := s.h - l
            if s.k + m > 8 ∨ m > 4 ∨ q - (q - s.k - s.x - s.y - s.h) + t > 9 then
              (da.1 + z * Nat.choose s.h l * 4 ^ l * 111 ^ rem * 100 ^ (s.h - rem) * rad₁ j s.k m, da.2)
            else
              let raw : List (ℕ × ℕ × ℕ) :=
                if t = 1 ∧ l = 0 then
                  [(0, (q - s.k - s.x - s.y - s.h - s.w) * 1 * 40, 1 * 39), (1, s.w * 1 * 40, 1 * 39)]
                else
                  [(if l = 1 then 2 else 0, z * Nat.choose s.h l * 40 ^ m * (if l ≥ 2 then 4 ^ l else 1),
                    (selectionNum u₂ j (q - s.k - s.x - s.y - s.h) s.w).2 * 39 ^ m)]
              let maxW := min q 9 - s.k - s.x - s.y - m
              let chord : List (ℕ × ℕ × ℕ) :=
                if 3 ≤ j ∧ j ≤ 9 ∧ 0 < rem ∧ rem < maxW then [(0, maxW - rem, maxW), (maxW, rem, maxW)]
                else [(rem, 1, 1)]
              (da.1, raw.foldl (fun a1 rw =>
                if rw.2.1 = 0 then a1 else
                chord.foldl (fun a2 ch =>
                  if ch.2.1 = 0 then a2 else
                  ([(0, 1, 1)] : List (ℕ × ℕ × ℕ)).foldl (fun a3 mx =>
                    if mx.2.1 = 0 then a3 else
                    (m, rw.1, ch.1, mx.1, ceilDiv ((rw.2.1 * ch.2.1 * mx.2.1) <<< 20) (rw.2.2 * ch.2.2 * mx.2.2)) :: a3)
                  a2) a1) da.2)) (dropAcc, acc)
          (t + 1, inner.1, inner.2)) st =
      xs.foldl (fun (st : ℕ × ℕ × List RawTerm) z =>
        let t := st.1; let dropAcc := st.2.1; let acc := st.2.2
        if z = 0 then (t + 1, dropAcc, acc)
        else
          let inner := (List.range (s.h + 1)).foldl (fun (da : ℕ × List RawTerm) l =>
            let m := t + l; let rem := s.h - l
            if s.k + m > 8 ∨ m > 4 ∨ q - (q - s.k - s.x - s.y - s.h) + t > 9 then
              (da.1 + z * Nat.choose s.h l * 4 ^ l * 111 ^ rem * 100 ^ (s.h - rem) * rad₂ j s.k m, da.2)
            else
              let raw : List (ℕ × ℕ × ℕ) :=
                if t = 1 ∧ l = 0 then
                  [(0, (q - s.k - s.x - s.y - s.h - s.w) * 1 * 40, 1 * 39), (1, s.w * 1 * 40, 1 * 39)]
                else
                  [(if l = 1 then 2 else 0, z * Nat.choose s.h l * 40 ^ m * (if l ≥ 2 then 4 ^ l else 1),
                    (selectionNum u₂ j (q - s.k - s.x - s.y - s.h) s.w).2 * 39 ^ m)]
              let maxW := min q 9 - s.k - s.x - s.y - m
              let chord : List (ℕ × ℕ × ℕ) :=
                if 3 ≤ j ∧ j ≤ 9 ∧ 0 < rem ∧ rem < maxW then [(0, maxW - rem, maxW), (maxW, rem, maxW)]
                else [(rem, 1, 1)]
              (da.1, raw.foldl (fun a1 rw =>
                if rw.2.1 = 0 then a1 else
                chord.foldl (fun a2 ch =>
                  if ch.2.1 = 0 then a2 else
                  ([(0, 1, 1)] : List (ℕ × ℕ × ℕ)).foldl (fun a3 mx =>
                    if mx.2.1 = 0 then a3 else
                    (m, rw.1, ch.1, mx.1, ceilDiv ((rw.2.1 * ch.2.1 * mx.2.1) <<< 20) (rw.2.2 * ch.2.2 * mx.2.2)) :: a3)
                  a2) a1) da.2)) (dropAcc, acc)
          (t + 1, inner.1, inner.2)) st := by
    intro xs
    induction xs with
    | nil => intros; rfl
    | cons z rest ih =>
        intro st hst
        simp only [List.length_cons] at hst
        simp only [List.foldl_cons]
        by_cases hz : z = 0
        · simp only [hz, ite_true]
          exact ih _ (by omega)
        · simp only [if_neg hz]
          have hin : ∀ l ∈ List.range (s.h + 1), rad₁ j s.k (st.1 + l) = rad₂ j s.k (st.1 + l) := by
            intro l hl
            have hl_lt : l < s.h + 1 := List.mem_range.mp hl
            exact hrad_at (st.1 + l) (by omega)
          have hinner_eq :
              (List.range (s.h + 1)).foldl (fun (da : ℕ × List RawTerm) l =>
                let m := st.1 + l; let rem := s.h - l
                if s.k + m > 8 ∨ m > 4 ∨ q - (q - s.k - s.x - s.y - s.h) + st.1 > 9 then
                  (da.1 + z * Nat.choose s.h l * 4 ^ l * 111 ^ rem * 100 ^ (s.h - rem) * rad₁ j s.k m, da.2)
                else
                  let raw : List (ℕ × ℕ × ℕ) :=
                    if st.1 = 1 ∧ l = 0 then
                      [(0, (q - s.k - s.x - s.y - s.h - s.w) * 1 * 40, 1 * 39), (1, s.w * 1 * 40, 1 * 39)]
                    else
                      [(if l = 1 then 2 else 0, z * Nat.choose s.h l * 40 ^ m * (if l ≥ 2 then 4 ^ l else 1),
                        (selectionNum u₂ j (q - s.k - s.x - s.y - s.h) s.w).2 * 39 ^ m)]
                  let maxW := min q 9 - s.k - s.x - s.y - m
                  let chord : List (ℕ × ℕ × ℕ) :=
                    if 3 ≤ j ∧ j ≤ 9 ∧ 0 < rem ∧ rem < maxW then [(0, maxW - rem, maxW), (maxW, rem, maxW)]
                    else [(rem, 1, 1)]
                  (da.1, raw.foldl (fun a1 rw =>
                    if rw.2.1 = 0 then a1 else
                    chord.foldl (fun a2 ch =>
                      if ch.2.1 = 0 then a2 else
                      ([(0, 1, 1)] : List (ℕ × ℕ × ℕ)).foldl (fun a3 mx =>
                        if mx.2.1 = 0 then a3 else
                        (m, rw.1, ch.1, mx.1, ceilDiv ((rw.2.1 * ch.2.1 * mx.2.1) <<< 20) (rw.2.2 * ch.2.2 * mx.2.2)) :: a3)
                      a2) a1) da.2)) (st.2.1, st.2.2) =
              (List.range (s.h + 1)).foldl (fun (da : ℕ × List RawTerm) l =>
                let m := st.1 + l; let rem := s.h - l
                if s.k + m > 8 ∨ m > 4 ∨ q - (q - s.k - s.x - s.y - s.h) + st.1 > 9 then
                  (da.1 + z * Nat.choose s.h l * 4 ^ l * 111 ^ rem * 100 ^ (s.h - rem) * rad₂ j s.k m, da.2)
                else
                  let raw : List (ℕ × ℕ × ℕ) :=
                    if st.1 = 1 ∧ l = 0 then
                      [(0, (q - s.k - s.x - s.y - s.h - s.w) * 1 * 40, 1 * 39), (1, s.w * 1 * 40, 1 * 39)]
                    else
                      [(if l = 1 then 2 else 0, z * Nat.choose s.h l * 40 ^ m * (if l ≥ 2 then 4 ^ l else 1),
                        (selectionNum u₂ j (q - s.k - s.x - s.y - s.h) s.w).2 * 39 ^ m)]
                  let maxW := min q 9 - s.k - s.x - s.y - m
                  let chord : List (ℕ × ℕ × ℕ) :=
                    if 3 ≤ j ∧ j ≤ 9 ∧ 0 < rem ∧ rem < maxW then [(0, maxW - rem, maxW), (maxW, rem, maxW)]
                    else [(rem, 1, 1)]
                  (da.1, raw.foldl (fun a1 rw =>
                    if rw.2.1 = 0 then a1 else
                    chord.foldl (fun a2 ch =>
                      if ch.2.1 = 0 then a2 else
                      ([(0, 1, 1)] : List (ℕ × ℕ × ℕ)).foldl (fun a3 mx =>
                        if mx.2.1 = 0 then a3 else
                        (m, rw.1, ch.1, mx.1, ceilDiv ((rw.2.1 * ch.2.1 * mx.2.1) <<< 20) (rw.2.2 * ch.2.2 * mx.2.2)) :: a3)
                      a2) a1) da.2)) (st.2.1, st.2.2) := by
            have hfg : ∀ {α β : Type} (l : List α) (f g : β → α → β) (b : β),
                (∀ x ∈ l, ∀ acc, f acc x = g acc x) → l.foldl f b = l.foldl g b := by
              intro α β l f g
              induction l with
              | nil => intros; rfl
              | cons x xs ihl =>
                  intro b h
                  simp only [List.foldl_cons, h x (List.mem_cons.mpr (Or.inl rfl)) b]
                  exact ihl _ fun x' hx' acc => h x' (List.mem_cons.mpr (Or.inr hx')) acc
            refine hfg _ _ _ _ fun l hl da => ?_
            rw [hin l hl]
          rw [hinner_eq]
          exact ih _ (by omega)
  have heq := hfold selList (0, 0, []) (by dsimp only [selList]; rw [← hsel, hsel_len]; omega)
  rw [heq]

theorem checkStepAt_congr_rad_quota
    {q u₁ u₂ capN j : ℕ}
    {rad₁ rad₂ : ℕ → ℕ → ℕ → ℕ}
    {quota₁ quota₂ : ℕ → List (ℕ × ℕ × ℕ)}
    {sBank : NatBank} {eBank : EdgeBank}
    {cur₁ cur₂ next₁ next₂ : PairBank}
    (hj5 : 5 ≤ j)
    (hrad : checkRadEqAtBlock q rad₁ rad₂ j = true)
    (hcur : cur₁ = cur₂) (hnext : next₁ = next₂)
    (h1 : checkRange 0 (numStates capN)
      (checkStepAt q u₁ capN rad₁ quota₁ sBank eBank panelOnes panelMask j cur₁ next₁) = true) :
    checkRange 0 (numStates capN)
      (checkStepAt q u₂ capN rad₂ quota₂ sBank eBank panelOnes panelMask j cur₂ next₂) = true := by
  subst hcur; subst hnext
  have hsh : shapeOf u₁ j = shapeOf u₂ j := by
    unfold shapeOf; split_ifs <;> omega
  refine checkRange_of_forall fun rnk hrnk => ?_
  have hr := checkRange_zero h1 hrnk
  unfold checkStepAt at hr ⊢
  dsimp only at hr ⊢
  by_cases hsb : supportedB q j (getState sBank rnk) = true
  · rw [if_pos hsb] at hr ⊢
    have hro := rawOffers_congr_high (u₁ := u₁) (u₂ := u₂)
      (quota₁ := quota₁) (quota₂ := quota₂) hj5 hrad hsb
    have hap : stepAcc q u₁ capN rad₁ quota₁ eBank panelOnes panelMask j next₁ (getState sBank rnk) =
        stepAcc q u₂ capN rad₂ quota₂ eBank panelOnes panelMask j next₁ (getState sBank rnk) := by
      unfold stepAcc
      rw [hsh, hro]
    rw [← hsh, ← hro, ← hap]
    exact hr
  · have hnsb : supportedB q j (getState sBank rnk) = false := Bool.eq_false_iff.mpr hsb
    rw [hnsb]; rfl

#print axioms fastRank_eq
#print axioms guardBank_wf76_and_ok
#print axioms roundStepPair_ne_sentinel10
#print axioms checkedStepBank_wf_and_step
#print axioms checkStepAt_congr_rad_quota


theorem buildContractBank_congr_j4 (q capN sm1 sm2 : ℕ) (sBank : NatBank) (eBank : EdgeBank)
    (pOnes pMask : ℕ) (nextBank : PairBank) :
    buildContractBank q 16 capN sm1 4 sBank eBank pOnes pMask nextBank =
      buildContractBank q 32 capN sm2 4 sBank eBank pOnes pMask nextBank := by
  unfold buildContractBank
  congr 1
  funext cIdx
  unfold contractLeaf shapeOf activeShiftB
  rfl

theorem checkContractMeta_congr_j4 (q capN : ℕ) (sBank : NatBank) (eBank : EdgeBank) :
    checkContractMeta q 16 capN 4 sBank eBank = checkContractMeta q 32 capN 4 sBank eBank := by
  funext qr
  unfold checkContractMeta shapeOf
  rfl


theorem pbEq16 (f : ℕ → ℕ × ℕ) (t : PairBank)
    (hc : t.canonTop 4 = true := by decide +kernel)
    (h0 : t.nav 4 0 = PairBank.build f 7 0 16 := by decide +kernel)
    (h1 : t.nav 4 1 = PairBank.build f 7 1 16 := by decide +kernel)
    (h2 : t.nav 4 2 = PairBank.build f 7 2 16 := by decide +kernel)
    (h3 : t.nav 4 3 = PairBank.build f 7 3 16 := by decide +kernel)
    (h4 : t.nav 4 4 = PairBank.build f 7 4 16 := by decide +kernel)
    (h5 : t.nav 4 5 = PairBank.build f 7 5 16 := by decide +kernel)
    (h6 : t.nav 4 6 = PairBank.build f 7 6 16 := by decide +kernel)
    (h7 : t.nav 4 7 = PairBank.build f 7 7 16 := by decide +kernel)
    (h8 : t.nav 4 8 = PairBank.build f 7 8 16 := by decide +kernel)
    (h9 : t.nav 4 9 = PairBank.build f 7 9 16 := by decide +kernel)
    (h10 : t.nav 4 10 = PairBank.build f 7 10 16 := by decide +kernel)
    (h11 : t.nav 4 11 = PairBank.build f 7 11 16 := by decide +kernel)
    (h12 : t.nav 4 12 = PairBank.build f 7 12 16 := by decide +kernel)
    (h13 : t.nav 4 13 = PairBank.build f 7 13 16 := by decide +kernel)
    (h14 : t.nav 4 14 = PairBank.build f 7 14 16 := by decide +kernel)
    (h15 : t.nav 4 15 = PairBank.build f 7 15 16 := by decide +kernel) :
    t = PairBank.build f 11 0 1 :=
  PairBank.eq_build_of_navOK f 7 4 16 t rfl hc
    ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,trivial⟩

end Uniform2754.ChainDetailed.Product.CellCommon
