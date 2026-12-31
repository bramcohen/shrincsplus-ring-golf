import Uniform2752FinalPProductCellCommonV2
import Uniform2752FinalPProductCell6_16Data
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product.Cell6_16
set_option Elab.async false
open Finset
open Uniform2754.ChainCompact
open Short2755.Primary.RootGame
open Short2755.Primary.RateAudit
open Short2755.Primary.RootGame.Alias29
set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000
def roundExactTerm6_16 (tm : CellCommon.ExactRawTerm) : RawTerm :=
 (tm.1, tm.2.1, tm.2.2.1, tm.2.2.2.1, ceilDiv tm.2.2.2.2.1 tm.2.2.2.2.2)
def rawOffersExact6_16 (j : ℕ) (s : Mix.State) : (ℕ × ℕ) × List CellCommon.ExactRawTerm :=
  let n := 6 - s.k - s.x - s.y - s.h
  let selP := selectionNum6_16 j n s.w
  let sel := selP.1
  let selDen := selP.2
  let ad := alpha6_16 j
  let aNum := ad.1
  let aDen := ad.2
  let prec := 40 + 12 * (10 - j) + 80
  let init : ℕ × ℕ × List CellCommon.ExactRawTerm := (0, 0, [])
  let res := sel.foldl (fun (st : ℕ × ℕ × List CellCommon.ExactRawTerm) z =>
    let t := st.1
    let dropAcc := st.2.1
    let acc := st.2.2
    if z = 0 then (t + 1, dropAcc, acc)
    else
      let inner := (List.range (s.h + 1)).foldl (fun (da : ℕ × List CellCommon.ExactRawTerm) l =>
        let m := t + l
        let rem := s.h - l
        if s.k + m > 8 ∨ m > 4 ∨ 6 - n + t > 9 then
          let termDrop := z * Nat.choose s.h l * 4 ^ l * 111 ^ rem *
            100 ^ (s.h - rem) * rad6_16 j s.k m
          (da.1 + termDrop, da.2)
        else
          let raw : List (ℕ × ℕ × ℕ) :=
            if t = 1 ∧ l = 0 then
              [(0, (n - s.w) * aNum * 40, aDen * 39), (1, s.w * aNum * 40, aDen * 39)]
            else
              let mult := if l ≥ 2 then 4 ^ l else 1
              [(if l = 1 then 2 else 0, z * Nat.choose s.h l * 40 ^ m * mult, selDen * 39 ^ m)]
          let maxW := 6 - s.k - s.x - s.y - m
          let chord : List (ℕ × ℕ × ℕ) :=
            if 3 ≤ j ∧ j ≤ 9 ∧ 0 < rem ∧ rem < maxW then
              [(0, maxW - rem, maxW), (maxW, rem, maxW)]
            else [(rem, 1, 1)]
          let mix : List (ℕ × ℕ × ℕ) :=
            if j = 3 then quota6_16 (min 6 (6 - n + s.w + t)) else [(0, 1, 1)]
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
private theorem foldl_hom6 {α β γ : Type} (h : α → β) (f : α → γ → α) (g : β → γ → β)
  (hstep : ∀ a c, h (f a c) = g (h a) c) :
  ∀ (xs : List γ) (a : α), h (xs.foldl f a) = xs.foldl g (h a)
 | [], _ => rfl
 | c :: cs, a => by
     change h (cs.foldl f (f a c)) = cs.foldl g (g (h a) c)
     rw [← hstep a c]
     exact foldl_hom6 h f g hstep cs (f a c)
private theorem mix_foldl_round6 (m role older w1 d1 s1 e1 : ℕ)
  (mix : List (ℕ × ℕ × ℕ)) (a3 : List CellCommon.ExactRawTerm) :
  (mix.foldl (fun acc mx =>
    if mx.2.1 = 0 then acc else
    let wtNum := (w1 * s1 * mx.2.1) <<< 20
    let wtDen := d1 * e1 * mx.2.2
    (m, role, older, mx.1, wtNum, wtDen) :: acc) a3).map roundExactTerm6_16 =
  mix.foldl (fun acc mx =>
   if mx.2.1 = 0 then acc else
   let wt := ceilDiv ((w1 * s1 * mx.2.1) <<< 20) (d1 * e1 * mx.2.2)
   (m, role, older, mx.1, wt) :: acc) (a3.map roundExactTerm6_16) := by
 refine foldl_hom6 (List.map roundExactTerm6_16) _ _ (fun acc mx => ?_) mix a3
 dsimp only
 by_cases h0 : mx.2.1 = 0
 · rw [if_pos h0, if_pos h0] <;> rfl
 · rw [if_neg h0, if_neg h0] <;> rfl
private theorem chord_foldl_round6 (m role w1 d1 : ℕ)
  (chord mix : List (ℕ × ℕ × ℕ)) (a2 : List CellCommon.ExactRawTerm) :
  (chord.foldl (fun acc ch =>
    if ch.2.1 = 0 then acc else
    mix.foldl (fun a3 mx =>
     if mx.2.1 = 0 then a3 else
     let wtNum := (w1 * ch.2.1 * mx.2.1) <<< 20
     let wtDen := d1 * ch.2.2 * mx.2.2
     (m, role, ch.1, mx.1, wtNum, wtDen) :: a3) acc) a2).map roundExactTerm6_16 =
  chord.foldl (fun acc ch =>
   if ch.2.1 = 0 then acc else
   mix.foldl (fun a3 mx =>
    if mx.2.1 = 0 then a3 else
    let wt := ceilDiv ((w1 * ch.2.1 * mx.2.1) <<< 20) (d1 * ch.2.2 * mx.2.2)
    (m, role, ch.1, mx.1, wt) :: a3) acc) (a2.map roundExactTerm6_16) := by
 refine foldl_hom6 (List.map roundExactTerm6_16) _ _ (fun acc ch => ?_) chord a2
 dsimp only
 by_cases h0 : ch.2.1 = 0
 · rw [if_pos h0, if_pos h0] <;> rfl
 · rw [if_neg h0, if_neg h0]
   exact mix_foldl_round6 m role ch.1 w1 d1 ch.2.1 ch.2.2 mix acc
private theorem raw_foldl_round6 (m : ℕ)
  (raw chord mix : List (ℕ × ℕ × ℕ)) (a1 : List CellCommon.ExactRawTerm) :
  (raw.foldl (fun acc rw0 =>
    if rw0.2.1 = 0 then acc else
    chord.foldl (fun a2 ch =>
     if ch.2.1 = 0 then a2 else
     mix.foldl (fun a3 mx =>
      if mx.2.1 = 0 then a3 else
      let wtNum := (rw0.2.1 * ch.2.1 * mx.2.1) <<< 20
      let wtDen := rw0.2.2 * ch.2.2 * mx.2.2
      (m, rw0.1, ch.1, mx.1, wtNum, wtDen) :: a3) a2) acc) a1).map roundExactTerm6_16 =
  raw.foldl (fun acc rw0 =>
   if rw0.2.1 = 0 then acc else
   chord.foldl (fun a2 ch =>
    if ch.2.1 = 0 then a2 else
    mix.foldl (fun a3 mx =>
     if mx.2.1 = 0 then a3 else
     let wt := ceilDiv ((rw0.2.1 * ch.2.1 * mx.2.1) <<< 20) (rw0.2.2 * ch.2.2 * mx.2.2)
     (m, rw0.1, ch.1, mx.1, wt) :: a3) a2) acc) (a1.map roundExactTerm6_16) := by
 refine foldl_hom6 (List.map roundExactTerm6_16) _ _ (fun acc rw0 => ?_) raw a1
 dsimp only
 by_cases h0 : rw0.2.1 = 0
 · rw [if_pos h0, if_pos h0] <;> rfl
 · rw [if_neg h0, if_neg h0]
   exact chord_foldl_round6 m rw0.1 rw0.2.1 rw0.2.2 chord mix acc
private def mapDA6 (da : ℕ × List CellCommon.ExactRawTerm) : ℕ × List RawTerm :=
 (da.1, da.2.map roundExactTerm6_16)
private def mapST6 (st : ℕ × ℕ × List CellCommon.ExactRawTerm) : ℕ × ℕ × List RawTerm :=
 (st.1, st.2.1, st.2.2.map roundExactTerm6_16)
theorem rawOffersExact6_16_round (j : ℕ) (s : Mix.State) :
  ceilDiv (rawOffersExact6_16 j s).1.1 (rawOffersExact6_16 j s).1.2 =
   (rawOffers6_16 j s).1 ∧
  ((rawOffersExact6_16 j s).2).map roundExactTerm6_16 =
   (rawOffers6_16 j s).2 := by
 let n := 6 - s.k - s.x - s.y - s.h
 let selP := selectionNum6_16 j n s.w
 let sel := selP.1
 let selDen := selP.2
 let ad := alpha6_16 j
 let aNum := ad.1
 let aDen := ad.2
 let prec := 40 + 12 * (10 - j) + 80
 let stepInnerE (t z : ℕ) (da : ℕ × List CellCommon.ExactRawTerm) (l : ℕ) :
     ℕ × List CellCommon.ExactRawTerm :=
  let m := t + l
  let rem := s.h - l
  if s.k + m > 8 ∨ m > 4 ∨ 6 - n + t > 9 then
   let termDrop := z * Nat.choose s.h l * 4 ^ l * 111 ^ rem *
    100 ^ (s.h - rem) * rad6_16 j s.k m
   (da.1 + termDrop, da.2)
  else
   let raw : List (ℕ × ℕ × ℕ) :=
    if t = 1 ∧ l = 0 then
     [(0, (n - s.w) * aNum * 40, aDen * 39), (1, s.w * aNum * 40, aDen * 39)]
    else
     let mult := if l ≥ 2 then 4 ^ l else 1
     [(if l = 1 then 2 else 0, z * Nat.choose s.h l * 40 ^ m * mult, selDen * 39 ^ m)]
   let maxW := 6 - s.k - s.x - s.y - m
   let chord : List (ℕ × ℕ × ℕ) :=
    if 3 ≤ j ∧ j ≤ 9 ∧ 0 < rem ∧ rem < maxW then
     [(0, maxW - rem, maxW), (maxW, rem, maxW)]
    else [(rem, 1, 1)]
   let mix : List (ℕ × ℕ × ℕ) :=
    if j = 3 then quota6_16 (min 6 (6 - n + s.w + t)) else [(0, 1, 1)]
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
  if s.k + m > 8 ∨ m > 4 ∨ 6 - n + t > 9 then
   let termDrop := z * Nat.choose s.h l * 4 ^ l * 111 ^ rem *
    100 ^ (s.h - rem) * rad6_16 j s.k m
   (da.1 + termDrop, da.2)
  else
   let raw : List (ℕ × ℕ × ℕ) :=
    if t = 1 ∧ l = 0 then
     [(0, (n - s.w) * aNum * 40, aDen * 39), (1, s.w * aNum * 40, aDen * 39)]
    else
     let mult := if l ≥ 2 then 4 ^ l else 1
     [(if l = 1 then 2 else 0, z * Nat.choose s.h l * 40 ^ m * mult, selDen * 39 ^ m)]
   let maxW := 6 - s.k - s.x - s.y - m
   let chord : List (ℕ × ℕ × ℕ) :=
    if 3 ≤ j ∧ j ≤ 9 ∧ 0 < rem ∧ rem < maxW then
     [(0, maxW - rem, maxW), (maxW, rem, maxW)]
    else [(rem, 1, 1)]
   let mix : List (ℕ × ℕ × ℕ) :=
    if j = 3 then quota6_16 (min 6 (6 - n + s.w + t)) else [(0, 1, 1)]
   let tA' := raw.foldl (fun a1 rw0 =>
    if rw0.2.1 = 0 then a1 else
    chord.foldl (fun a2 ch =>
       if ch.2.1 = 0 then a2 else
       mix.foldl (fun a3 mx =>
        if mx.2.1 = 0 then a3 else
        let wt := ceilDiv ((rw0.2.1 * ch.2.1 * mx.2.1) <<< 20) (rw0.2.2 * ch.2.2 * mx.2.2)
        (m, rw0.1, ch.1, mx.1, wt) :: a3) a2) a1) da.2
   (da.1, tA')
 have hInner : ∀ (t z : ℕ) (da0 : ℕ × List CellCommon.ExactRawTerm),
   mapDA6 ((List.range (s.h + 1)).foldl (stepInnerE t z) da0) =
   (List.range (s.h + 1)).foldl (stepInnerR t z) (mapDA6 da0) := by
  intro t z da0
  refine foldl_hom6 mapDA6 (stepInnerE t z) (stepInnerR t z) (fun da l => ?_)
   (List.range (s.h + 1)) da0
  dsimp only [stepInnerE, stepInnerR]
  by_cases hdrop : s.k + (t + l) > 8 ∨ t + l > 4 ∨ 6 - n + t > 9
  · rw [if_pos hdrop, if_pos hdrop] <;> rfl
  · rw [if_neg hdrop, if_neg hdrop]
    exact Prod.ext rfl (raw_foldl_round6 (t + l) _ _ _ da.2)
 let stepOuterE (st : ℕ × ℕ × List CellCommon.ExactRawTerm) (z : ℕ) :
     ℕ × ℕ × List CellCommon.ExactRawTerm :=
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
 let initE : ℕ × ℕ × List CellCommon.ExactRawTerm := (0, 0, [])
 let initR : ℕ × ℕ × List RawTerm := (0, 0, [])
 let resE := sel.foldl stepOuterE initE
 let resR := sel.foldl stepOuterR initR
 have hres : mapST6 resE = resR := by
  exact foldl_hom6 mapST6 stepOuterE stepOuterR (fun st z => by
   dsimp only [stepOuterE, stepOuterR]
   by_cases hz : z = 0
   · rw [if_pos hz, if_pos hz] <;> rfl
   · rw [if_neg hz, if_neg hz]
     have hi := hInner st.1 z (st.2.1, st.2.2)
     exact Prod.ext rfl (Prod.ext (congrArg Prod.fst hi) (congrArg Prod.snd hi)))
   sel initE
 have hdrop_eq : resE.2.1 = resR.2.1 := congrArg (fun p => p.2.1) hres
 have hacc_eq : resE.2.2.map roundExactTerm6_16 = resR.2.2 := congrArg (fun p => p.2.2) hres
 let payDen := selDen * 100 ^ s.h * 39 ^ n * 100 ^ (2 * (s.x + s.y)) * 2 ^ (244 - prec)
 have hpay_eq :
   ceilDiv (resE.2.1 * 40 ^ n * 111 ^ (2 * (s.x + s.y))) payDen =
   ceilDiv (resR.2.1 * 40 ^ n * 111 ^ (2 * (s.x + s.y))) payDen :=
  congrArg (fun d => ceilDiv (d * 40 ^ n * 111 ^ (2 * (s.x + s.y))) payDen) hdrop_eq
 have hrev_eq : resE.2.2.reverse.map roundExactTerm6_16 = resR.2.2.reverse := by
  rw [List.map_reverse, hacc_eq]
 exact ⟨hpay_eq, hrev_eq⟩
open scoped Classical
noncomputable section
private theorem ceilDiv_eq_common (A B : ℕ) : CellCommon.ceilDiv A B = ceilDiv A B := rfl
private theorem rat_ceil_div_eq_ceilDiv6_all (A B : ℕ) :
  ((⌈(A : ℚ) / (B : ℚ)⌉ : ℤ) : ℚ) = (ceilDiv A B : ℚ) := by
 rw [CellCommon.rat_ceil_div_eq_ceilDiv_all, ceilDiv_eq_common]
def mkExactItem6_16 (sh : ℕ) (s : Mix.State) (tm : CellCommon.ExactRawTerm) : Item where
 wt := (tm.2.2.2.2.1 : ℚ) / (tm.2.2.2.2.2 : ℚ)
 shift := tm.2.2.2.1
 succ := (rankGroup6_16 sh tm.2.1 s.k tm.1).map fun e =>
  (nextState6 s tm.1 tm.2.2.1 e, edgeVec e)
def Oe6_16 : ExactOffers where
 exactPayment j s :=
  let p := (rawOffersExact6_16 j s).1
  (p.1 : ℚ) / (p.2 : ℚ)
 exactItems j s :=
  (rawOffersExact6_16 j s).2.map (mkExactItem6_16 (shapeOf6_16 j) s)
theorem mkExactItem6_16_round (sh : ℕ) (s : Mix.State) (tm : CellCommon.ExactRawTerm) :
  { mkExactItem6_16 sh s tm with
    wt := ((⌈(mkExactItem6_16 sh s tm).wt⌉ : ℤ) : ℚ) } =
  mkItem6_16 sh s (roundExactTerm6_16 tm) := by
 unfold mkExactItem6_16 mkItem6_16 roundExactTerm6_16
 dsimp only
 rw [rat_ceil_div_eq_ceilDiv6_all]
theorem roundOffers_Oe6_16 : roundOffers Oe6_16 = O6_16 := by
  have hpay : (fun j s =>
      ((⌈((rawOffersExact6_16 j s).1.1 : ℚ) /
         ((rawOffersExact6_16 j s).1.2 : ℚ)⌉ : ℤ) : ℚ)) =
      (fun j s => ((rawOffers6_16 j s).1 : ℚ)) := by
    funext j s
    rw [rat_ceil_div_eq_ceilDiv6_all, (rawOffersExact6_16_round j s).1]
  have hitems : (fun j s =>
      ((rawOffersExact6_16 j s).2.map (mkExactItem6_16 (shapeOf6_16 j) s)).map
        (fun it => { it with wt := ((⌈it.wt⌉ : ℤ) : ℚ) })) =
      (fun j s => (rawOffers6_16 j s).2.map (mkItem6_16 (shapeOf6_16 j) s)) := by
    funext j s
    rw [List.map_map]
    have hcomp : ((fun it : Item => { it with wt := ((⌈it.wt⌉ : ℤ) : ℚ) }) ∘
        mkExactItem6_16 (shapeOf6_16 j) s) =
        (mkItem6_16 (shapeOf6_16 j) s ∘ roundExactTerm6_16) := by
      funext tm
      exact mkExactItem6_16_round (shapeOf6_16 j) s tm
    rw [hcomp, ← List.map_map, (rawOffersExact6_16_round j s).2]
  exact congrArg₂ Offers.mk hpay hitems
theorem hOe6_16 : OffersOK 6 Oe6_16 := by
  intro j hj s hs
  refine ⟨?_, ?_⟩
  · show 0 ≤ ((rawOffersExact6_16 j s).1.1 : ℚ) / ((rawOffersExact6_16 j s).1.2 : ℚ)
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · intro it hit
    change it ∈ (rawOffersExact6_16 j s).2.map (mkExactItem6_16 (shapeOf6_16 j) s) at hit
    rw [List.mem_map] at hit
    rcases hit with ⟨tm, htm, rfl⟩
    refine ⟨?_, ?_⟩
    · show 0 ≤ (tm.2.2.2.2.1 : ℚ) / (tm.2.2.2.2.2 : ℚ)
      exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · have htm_r : roundExactTerm6_16 tm ∈ (rawOffers6_16 j s).2 := by
        rw [← (rawOffersExact6_16_round j s).2]
        exact List.mem_map.mpr ⟨tm, htm, rfl⟩
      have hit_r : mkItem6_16 (shapeOf6_16 j) s (roundExactTerm6_16 tm) ∈
          O6_16.items j s := by
        change mkItem6_16 (shapeOf6_16 j) s (roundExactTerm6_16 tm) ∈
          (rawOffers6_16 j s).2.map (mkItem6_16 (shapeOf6_16 j) s)
        exact List.mem_map.mpr ⟨roundExactTerm6_16 tm, htm_r, rfl⟩
      exact (receipt6_16.wt j hj s hs _ hit_r).2
theorem receiptV2_6_16 : Receipt 6 V6_16 (roundOffers Oe6_16) G6_16 := by
 rw [roundOffers_Oe6_16]
 exact receipt6_16
#print axioms rawOffersExact6_16_round
#print axioms roundOffers_Oe6_16
#print axioms hOe6_16
#print axioms receiptV2_6_16
end
end Uniform2754.ChainDetailed.Product.Cell6_16
