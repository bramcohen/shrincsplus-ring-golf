import Uniform2752FinalPProductCellCommon
import Uniform2752FinalPProductCellTableCV2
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
abbrev ExactRawTerm := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
def roundExactTerm (tm : ExactRawTerm) : RawTerm :=
 (tm.1, tm.2.1, tm.2.2.1, tm.2.2.2.1, ceilDiv tm.2.2.2.2.1 tm.2.2.2.2.2)
def rawOffersExact (q u : ℕ) (rad : ℕ → ℕ → ℕ → ℕ) (quota : ℕ → List (ℕ × ℕ × ℕ))
    (j : ℕ) (s : Mix.State) : (ℕ × ℕ) × List ExactRawTerm :=
  let n := q - s.k - s.x - s.y - s.h
  let selP := selectionNum u j n s.w
  let sel := selP.1
  let selDen := selP.2
  let ad := alphaOf u j
  let aNum := ad.1
  let aDen := ad.2
  let prec := 40 + 12 * (10 - j) + 80
  let init : ℕ × ℕ × List ExactRawTerm := (0, 0, [])
  let res := sel.foldl (fun (st : ℕ × ℕ × List ExactRawTerm) z =>
    let t := st.1
    let dropAcc := st.2.1
    let acc := st.2.2
    if z = 0 then (t + 1, dropAcc, acc)
    else
      let inner := (List.range (s.h + 1)).foldl (fun (da : ℕ × List ExactRawTerm) l =>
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
          let tA' := raw.foldl (fun a1 rw0 =>
            if rw0.2.1 = 0 then a1 else
            chord.foldl (fun a2 ch =>
              if ch.2.1 = 0 then a2 else
              mix.foldl (fun a3 mx =>
                if mx.2.1 = 0 then a3 else
                let wtNum := (rw0.2.1 * ch.2.1 * mx.2.1) <<< 20
                let wtDen := rw0.2.2 * ch.2.2 * mx.2.2
                (m, rw0.1, ch.1, mx.1, wtNum, wtDen) :: a3) a2) a1) da.2
          (da.1, tA')) (dropAcc, acc)
      (t + 1, inner.1, inner.2)) init
  let payNum := res.2.1 * 40 ^ n * 111 ^ (2 * (s.x + s.y))
  let payDen := selDen * 100 ^ s.h * 39 ^ n * 100 ^ (2 * (s.x + s.y)) * 2 ^ (244 - prec)
  ((payNum, payDen), res.2.2.reverse)
private theorem foldl_hom {α β γ : Type} (h : α → β) (f : α → γ → α) (g : β → γ → β)
  (hstep : ∀ a c, h (f a c) = g (h a) c) :
  ∀ (xs : List γ) (a : α), h (xs.foldl f a) = xs.foldl g (h a)
 | [], _ => rfl
 | c :: cs, a => by
     change h (cs.foldl f (f a c)) = cs.foldl g (g (h a) c)
     rw [← hstep a c]
     exact foldl_hom h f g hstep cs (f a c)
private theorem mix_foldl_round (m role older w1 d1 s1 e1 : ℕ)
  (mix : List (ℕ × ℕ × ℕ)) (a3 : List ExactRawTerm) :
  (mix.foldl (fun acc mx =>
    if mx.2.1 = 0 then acc else
    let wtNum := (w1 * s1 * mx.2.1) <<< 20
    let wtDen := d1 * e1 * mx.2.2
    (m, role, older, mx.1, wtNum, wtDen) :: acc) a3).map roundExactTerm =
  mix.foldl (fun acc mx =>
   if mx.2.1 = 0 then acc else
   let wt := ceilDiv ((w1 * s1 * mx.2.1) <<< 20) (d1 * e1 * mx.2.2)
   (m, role, older, mx.1, wt) :: acc) (a3.map roundExactTerm) := by
 refine foldl_hom (List.map roundExactTerm) _ _ (fun acc mx => ?_) mix a3
 dsimp only
 by_cases h0 : mx.2.1 = 0
 · rw [if_pos h0, if_pos h0] <;> rfl
 · rw [if_neg h0, if_neg h0] <;> rfl
private theorem chord_foldl_round (m role w1 d1 : ℕ)
  (chord mix : List (ℕ × ℕ × ℕ)) (a2 : List ExactRawTerm) :
  (chord.foldl (fun acc ch =>
    if ch.2.1 = 0 then acc else
    mix.foldl (fun a3 mx =>
     if mx.2.1 = 0 then a3 else
     let wtNum := (w1 * ch.2.1 * mx.2.1) <<< 20
     let wtDen := d1 * ch.2.2 * mx.2.2
     (m, role, ch.1, mx.1, wtNum, wtDen) :: a3) acc) a2).map roundExactTerm =
  chord.foldl (fun acc ch =>
   if ch.2.1 = 0 then acc else
   mix.foldl (fun a3 mx =>
    if mx.2.1 = 0 then a3 else
    let wt := ceilDiv ((w1 * ch.2.1 * mx.2.1) <<< 20) (d1 * ch.2.2 * mx.2.2)
    (m, role, ch.1, mx.1, wt) :: a3) acc) (a2.map roundExactTerm) := by
 refine foldl_hom (List.map roundExactTerm) _ _ (fun acc ch => ?_) chord a2
 dsimp only
 by_cases h0 : ch.2.1 = 0
 · rw [if_pos h0, if_pos h0] <;> rfl
 · rw [if_neg h0, if_neg h0]
   exact mix_foldl_round m role ch.1 w1 d1 ch.2.1 ch.2.2 mix acc
private theorem raw_foldl_round (m : ℕ)
  (raw chord mix : List (ℕ × ℕ × ℕ)) (a1 : List ExactRawTerm) :
  (raw.foldl (fun acc rw0 =>
    if rw0.2.1 = 0 then acc else
    chord.foldl (fun a2 ch =>
     if ch.2.1 = 0 then a2 else
     mix.foldl (fun a3 mx =>
      if mx.2.1 = 0 then a3 else
      let wtNum := (rw0.2.1 * ch.2.1 * mx.2.1) <<< 20
      let wtDen := rw0.2.2 * ch.2.2 * mx.2.2
      (m, rw0.1, ch.1, mx.1, wtNum, wtDen) :: a3) a2) acc) a1).map roundExactTerm =
  raw.foldl (fun acc rw0 =>
   if rw0.2.1 = 0 then acc else
   chord.foldl (fun a2 ch =>
    if ch.2.1 = 0 then a2 else
    mix.foldl (fun a3 mx =>
     if mx.2.1 = 0 then a3 else
     let wt := ceilDiv ((rw0.2.1 * ch.2.1 * mx.2.1) <<< 20) (rw0.2.2 * ch.2.2 * mx.2.2)
     (m, rw0.1, ch.1, mx.1, wt) :: a3) a2) acc) (a1.map roundExactTerm) := by
 refine foldl_hom (List.map roundExactTerm) _ _ (fun acc rw0 => ?_) raw a1
 dsimp only
 by_cases h0 : rw0.2.1 = 0
 · rw [if_pos h0, if_pos h0] <;> rfl
 · rw [if_neg h0, if_neg h0]
   exact chord_foldl_round m rw0.1 rw0.2.1 rw0.2.2 chord mix acc
private def mapDA (da : ℕ × List ExactRawTerm) : ℕ × List RawTerm :=
 (da.1, da.2.map roundExactTerm)
private def mapST (st : ℕ × ℕ × List ExactRawTerm) : ℕ × ℕ × List RawTerm :=
 (st.1, st.2.1, st.2.2.map roundExactTerm)
theorem rawOffersExact_round (q u : ℕ)
  (rad : ℕ → ℕ → ℕ → ℕ) (quota : ℕ → List (ℕ × ℕ × ℕ))
  (j : ℕ) (s : Mix.State) :
  ceilDiv (rawOffersExact q u rad quota j s).1.1 (rawOffersExact q u rad quota j s).1.2 =
   (rawOffers q u rad quota j s).1 ∧
  ((rawOffersExact q u rad quota j s).2).map roundExactTerm =
   (rawOffers q u rad quota j s).2 := by
 let n := q - s.k - s.x - s.y - s.h
 let selP := selectionNum u j n s.w
 let sel := selP.1
 let selDen := selP.2
 let ad := alphaOf u j
 let aNum := ad.1
 let aDen := ad.2
 let prec := 40 + 12 * (10 - j) + 80
 let stepInnerE (t z : ℕ) (da : ℕ × List ExactRawTerm) (l : ℕ) : ℕ × List ExactRawTerm :=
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
   let tA' := raw.foldl (fun a1 rw0 =>
    if rw0.2.1 = 0 then a1 else
    chord.foldl (fun a2 ch =>
       if ch.2.1 = 0 then a2 else
       mix.foldl (fun a3 mx =>
        if mx.2.1 = 0 then a3 else
        let wtNum := (rw0.2.1 * ch.2.1 * mx.2.1) <<< 20
        let wtDen := rw0.2.2 * ch.2.2 * mx.2.2
        (m, rw0.1, ch.1, mx.1, wtNum, wtDen) :: a3) a2) a1) da.2
   (da.1, tA')
 let stepInnerR (t z : ℕ) (da : ℕ × List RawTerm) (l : ℕ) : ℕ × List RawTerm :=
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
   let tA' := raw.foldl (fun a1 rw0 =>
    if rw0.2.1 = 0 then a1 else
    chord.foldl (fun a2 ch =>
       if ch.2.1 = 0 then a2 else
       mix.foldl (fun a3 mx =>
        if mx.2.1 = 0 then a3 else
        let wt := ceilDiv ((rw0.2.1 * ch.2.1 * mx.2.1) <<< 20) (rw0.2.2 * ch.2.2 * mx.2.2)
        (m, rw0.1, ch.1, mx.1, wt) :: a3) a2) a1) da.2
   (da.1, tA')
 have hInner : ∀ (t z : ℕ) (da0 : ℕ × List ExactRawTerm),
   mapDA ((List.range (s.h + 1)).foldl (stepInnerE t z) da0) =
   (List.range (s.h + 1)).foldl (stepInnerR t z) (mapDA da0) := by
  intro t z da0
  refine foldl_hom mapDA (stepInnerE t z) (stepInnerR t z) (fun da l => ?_)
   (List.range (s.h + 1)) da0
  dsimp only [stepInnerE, stepInnerR]
  by_cases hdrop : s.k + (t + l) > 8 ∨ t + l > 4 ∨ q - n + t > 9
  · rw [if_pos hdrop, if_pos hdrop] <;> rfl
  · rw [if_neg hdrop, if_neg hdrop]
    exact Prod.ext rfl (raw_foldl_round (t + l) _ _ _ da.2)
 let stepOuterE (st : ℕ × ℕ × List ExactRawTerm) (z : ℕ) : ℕ × ℕ × List ExactRawTerm :=
  let t := st.1
  let dropAcc := st.2.1
  let acc := st.2.2
  if z = 0 then (t + 1, dropAcc, acc)
  else
   let inner := (List.range (s.h + 1)).foldl (stepInnerE t z) (dropAcc, acc)
   (t + 1, inner.1, inner.2)
 let stepOuterR (st : ℕ × ℕ × List RawTerm) (z : ℕ) : ℕ × ℕ × List RawTerm :=
  let t := st.1
  let dropAcc := st.2.1
  let acc := st.2.2
  if z = 0 then (t + 1, dropAcc, acc)
  else
   let inner := (List.range (s.h + 1)).foldl (stepInnerR t z) (dropAcc, acc)
   (t + 1, inner.1, inner.2)
 let initE : ℕ × ℕ × List ExactRawTerm := (0, 0, [])
 let initR : ℕ × ℕ × List RawTerm := (0, 0, [])
 let resE := sel.foldl stepOuterE initE
 let resR := sel.foldl stepOuterR initR
 have hres : mapST resE = resR := by
  exact foldl_hom mapST stepOuterE stepOuterR (fun st z => by
   dsimp only [stepOuterE, stepOuterR]
   by_cases hz : z = 0
   · rw [if_pos hz, if_pos hz] <;> rfl
   · rw [if_neg hz, if_neg hz]
     have hi := hInner st.1 z (st.2.1, st.2.2)
     exact Prod.ext rfl (Prod.ext (congrArg Prod.fst hi) (congrArg Prod.snd hi)))
   sel initE
 have hdrop_eq : resE.2.1 = resR.2.1 := congrArg (fun p => p.2.1) hres
 have hacc_eq : resE.2.2.map roundExactTerm = resR.2.2 := congrArg (fun p => p.2.2) hres
 let payDen := selDen * 100 ^ s.h * 39 ^ n * 100 ^ (2 * (s.x + s.y)) * 2 ^ (244 - prec)
 have hpay_eq :
   ceilDiv (resE.2.1 * 40 ^ n * 111 ^ (2 * (s.x + s.y))) payDen =
   ceilDiv (resR.2.1 * 40 ^ n * 111 ^ (2 * (s.x + s.y))) payDen :=
  congrArg (fun d => ceilDiv (d * 40 ^ n * 111 ^ (2 * (s.x + s.y))) payDen) hdrop_eq
 have hrev_eq : resE.2.2.reverse.map roundExactTerm = resR.2.2.reverse := by
  rw [List.map_reverse, hacc_eq]
 exact ⟨hpay_eq, hrev_eq⟩
open scoped Classical
noncomputable section
theorem rat_ceil_div_eq_ceilDiv_all (A B : ℕ) :
  ((⌈(A : ℚ) / (B : ℚ)⌉ : ℤ) : ℚ) = (ceilDiv A B : ℚ) := by
 rcases Nat.eq_zero_or_pos B with rfl | hB
 · have hd : ceilDiv A 0 = 0 := by simp [ceilDiv]
   have hq0 : (A : ℚ) / ((0 : ℕ) : ℚ) = 0 := by simp
   have hc0 : ⌈(0 : ℚ)⌉ = (0 : ℤ) := Int.ceil_eq_iff.mpr ⟨by norm_num, by norm_num⟩
   rw [hd, hq0, hc0]
   norm_num
 · rcases Nat.eq_zero_or_pos A with rfl | hA
   · have hd : ceilDiv 0 B = 0 := by
      unfold ceilDiv
      exact Nat.div_eq_of_lt (by omega)
     have hq0 : ((0 : ℕ) : ℚ) / (B : ℚ) = 0 := by simp
     have hc0 : ⌈(0 : ℚ)⌉ = (0 : ℤ) := Int.ceil_eq_iff.mpr ⟨by norm_num, by norm_num⟩
     rw [hd, hq0, hc0]
     norm_num
   · have hle : A ≤ B * ceilDiv A B := by
      have he := Nat.div_add_mod (A + B - 1) B
      have hz := Nat.mod_lt (A + B - 1) hB
      unfold ceilDiv
      omega
     have hpos : 0 < ceilDiv A B := by
      rcases Nat.eq_zero_or_pos (ceilDiv A B) with h0 | hp
      · rw [h0, Nat.mul_zero] at hle
        omega
      · exact hp
     obtain ⟨k, hk⟩ : ∃ k, ceilDiv A B = k + 1 := ⟨ceilDiv A B - 1, by omega⟩
     have hlt : B * k < A := by
      have he := Nat.div_add_mod (A + B - 1) B
      have hce : (A + B - 1) / B = k + 1 := by simpa [ceilDiv] using hk
      have hmul : B * (k + 1) = B * k + B := by ring
      rw [hce, hmul] at he
      omega
     have hBq : (0 : ℚ) < (B : ℚ) := by exact_mod_cast hB
     have hc : ⌈(A : ℚ) / (B : ℚ)⌉ = ((k + 1 : ℕ) : ℤ) := by
      rw [Int.ceil_eq_iff]
      constructor
      · rw [lt_div_iff₀ hBq]
        have hltQ : ((B * k : ℕ) : ℚ) < (A : ℚ) := by exact_mod_cast hlt
        push_cast at hltQ
        have heq1 : ((((k + 1 : ℕ) : ℤ) : ℚ) - 1) * (B : ℚ) = (B : ℚ) * (k : ℚ) := by
         push_cast; ring
        rw [heq1]
        exact hltQ
      · rw [div_le_iff₀ hBq]
        rw [hk] at hle
        have hleQ : (A : ℚ) ≤ ((B * (k + 1) : ℕ) : ℚ) := by exact_mod_cast hle
        push_cast at hleQ
        have heq2 : ((((k + 1 : ℕ) : ℤ) : ℚ)) * (B : ℚ) = (B : ℚ) * ((k : ℚ) + 1) := by
         push_cast; ring
        rw [heq2]
        exact hleQ
     rw [hc, hk]
     push_cast
     rfl
def mkExactItemOf (eBank : EdgeBank) (sh : ℕ) (s : Mix.State) (tm : ExactRawTerm) : Item where
 wt := (tm.2.2.2.2.1 : ℚ) / (tm.2.2.2.2.2 : ℚ)
 shift := tm.2.2.2.1
 succ := (eBank.get (groupIdx sh tm.2.1 s.k tm.1)).map fun e =>
  (nextStateKXY s.k s.x s.y tm.1 tm.2.2.1 e, edgeVec e)
def exactOffersOf (q u : ℕ) (rad : ℕ → ℕ → ℕ → ℕ) (quota : ℕ → List (ℕ × ℕ × ℕ))
    (eBank : EdgeBank) : ExactOffers where
 exactPayment j s :=
  let p := (rawOffersExact q u rad quota j s).1
  (p.1 : ℚ) / (p.2 : ℚ)
 exactItems j s :=
  (rawOffersExact q u rad quota j s).2.map (mkExactItemOf eBank (shapeOf u j) s)
theorem mkExactItemOf_round (eBank : EdgeBank) (sh : ℕ) (s : Mix.State) (tm : ExactRawTerm) :
  { mkExactItemOf eBank sh s tm with
    wt := ((⌈(mkExactItemOf eBank sh s tm).wt⌉ : ℤ) : ℚ) } =
  mkItemOf eBank sh s (roundExactTerm tm) := by
 unfold mkExactItemOf mkItemOf roundExactTerm
 dsimp only
 rw [rat_ceil_div_eq_ceilDiv_all]
theorem roundOffers_exactOffersOf_eq (q u : ℕ)
    (rad : ℕ → ℕ → ℕ → ℕ) (quota : ℕ → List (ℕ × ℕ × ℕ)) (eBank : EdgeBank) :
    roundOffers (exactOffersOf q u rad quota eBank) = offersOf q u rad quota eBank := by
  have hpay : (fun j s =>
      ((⌈((rawOffersExact q u rad quota j s).1.1 : ℚ) /
         ((rawOffersExact q u rad quota j s).1.2 : ℚ)⌉ : ℤ) : ℚ)) =
      (fun j s => ((rawOffers q u rad quota j s).1 : ℚ)) := by
    funext j s
    rw [rat_ceil_div_eq_ceilDiv_all, (rawOffersExact_round q u rad quota j s).1]
  have hitems : (fun j s =>
      ((rawOffersExact q u rad quota j s).2.map (mkExactItemOf eBank (shapeOf u j) s)).map
        (fun it => { it with wt := ((⌈it.wt⌉ : ℤ) : ℚ) })) =
      (fun j s => (rawOffers q u rad quota j s).2.map (mkItemOf eBank (shapeOf u j) s)) := by
    funext j s
    rw [List.map_map]
    have hcomp : ((fun it : Item => { it with wt := ((⌈it.wt⌉ : ℤ) : ℚ) }) ∘
        mkExactItemOf eBank (shapeOf u j) s) =
        (mkItemOf eBank (shapeOf u j) s ∘ roundExactTerm) := by
      funext tm
      exact mkExactItemOf_round eBank (shapeOf u j) s tm
    rw [hcomp, ← List.map_map, (rawOffersExact_round q u rad quota j s).2]
  exact congrArg₂ Offers.mk hpay hitems
theorem offersOK_of_receipt {q u : ℕ}
    {rad : ℕ → ℕ → ℕ → ℕ} {quota : ℕ → List (ℕ × ℕ × ℕ)}
    {eBank : EdgeBank} {V : ChainDetailed.Page} {G : Mix.State → ℕ → ℚ}
    (R : Receipt q V (offersOf q u rad quota eBank) G) :
    OffersOK q (exactOffersOf q u rad quota eBank) := by
  intro j hj s hs
  refine ⟨?_, ?_⟩
  · unfold exactOffersOf
    dsimp only
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · intro it hit
    unfold exactOffersOf at hit
    dsimp only at hit
    rw [List.mem_map] at hit
    rcases hit with ⟨tm, htm, rfl⟩
    refine ⟨?_, ?_⟩
    · unfold mkExactItemOf
      dsimp only
      exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · have htm_r : roundExactTerm tm ∈ (rawOffers q u rad quota j s).2 := by
        rw [← (rawOffersExact_round q u rad quota j s).2]
        exact List.mem_map.mpr ⟨tm, htm, rfl⟩
      have hit_r : mkItemOf eBank (shapeOf u j) s (roundExactTerm tm) ∈
          (offersOf q u rad quota eBank).items j s := by
        unfold offersOf
        dsimp only
        exact List.mem_map.mpr ⟨roundExactTerm tm, htm_r, rfl⟩
      exact (R.wt j hj s hs _ hit_r).2
theorem receiptExactOf {q u : ℕ}
  {rad : ℕ → ℕ → ℕ → ℕ} {quota : ℕ → List (ℕ × ℕ × ℕ)}
  {eBank : EdgeBank} {V : ChainDetailed.Page} {G : Mix.State → ℕ → ℚ}
  (R0 : Receipt q V (offersOf q u rad quota eBank) G) :
  Receipt q V (roundOffers (exactOffersOf q u rad quota eBank)) G := by
 rw [roundOffers_exactOffersOf_eq]
 exact R0
#print axioms rat_ceil_div_eq_ceilDiv_all
#print axioms rawOffersExact_round
#print axioms roundOffers_exactOffersOf_eq
#print axioms offersOK_of_receipt
end
end Uniform2754.ChainDetailed.Product.CellCommon
