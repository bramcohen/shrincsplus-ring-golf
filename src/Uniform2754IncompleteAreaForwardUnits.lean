import Uniform2754IncompleteAreaForwardSweep
import Uniform2754IncompleteAreaWideCounts
import Uniform2754IncompleteSideDecode
import Uniform2754IncompleteAreaWindowCheck
/-!
The units of `Uniform2754IncompleteAreaForwardSweep` are the area units.

`residDEq` .. `bankDEq` redo `residueEq` .. `bankEq` of `Uniform2754IncompleteSideWideResidue` and
`Uniform2754IncompleteAreaWideCounts` for a vector of distances `dist q ≤ 2048` in place of the
distances `0 .. n-1`: digit `q` of `bankD` is `areaUnits L h y (j,x) I E` for any stop `y` with
`y ≡ e + dist q (mod 2049)`, `e` the endpoint of `(j,x)` (the counts depend on the interval start
mod 2049 only, `startModZ`).  `unitsAtDigit`: digit `b` of `unitsAt e` is the area units of block `b`,
anchored at `Y0 + b·D`, at the endpoint `e`.  `decodeSEq` and `baseSEq`: the structural `lg` agrees
with `Nat.log2`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.Layout.Backward
open _root_.Uniform2754.SideEval _root_.Uniform2754.SideEval.Wide

theorem spanEq (j i : ℕ) : Fwd.areaSpan j i = Wide.areaSpan j i := rfl
theorem quotEq (j i : ℕ) : Fwd.areaQuot j i = Wide.areaQuot j i := rfl
theorem belowEqW (o z s : ℕ) : Fwd.below o z s = Wide.below o z s := rfl

/-! ### Structural log2 -/

theorem lgEq : ∀ (f r : ℕ), r < 2^f → Fwd.lg f r = Nat.log2 r
  | 0, r, h => by
    have : r = 0 := by simpa using h
    subst this; rfl
  | f+1, r, h => by
    unfold Fwd.lg
    by_cases hr : r ≤ 1
    · have : Nat.ble r 1 = true := Nat.ble_eq.mpr hr
      rw [this]
      interval_cases r <;> rfl
    · have : Nat.ble r 1 = false := by
        rw [Bool.eq_false_iff]; intro h'; exact hr (Nat.ble_eq.mp h')
      rw [this]
      dsimp only [cond]
      have h2 : r/2 < 2^f := by rw [pow_succ] at h; omega
      rw [lgEq f (r/2) h2, Nat.log2_def r]
      rw [if_pos (by omega)]

theorem radiusLe (b : ℕ) : radius b ≤ b := by unfold radius; omega

theorem decodeSEq {b : ℕ} (small : b < 4096) : Fwd.decodeS b = _root_.Uniform2754.SideEval.decode b := by
  unfold Fwd.decodeS _root_.Uniform2754.SideEval.decode
  rw [lgEq 12 _ (lt_of_le_of_lt (radiusLe b) (by simpa using small))]

theorem baseSEq (j x p : ℕ) : Fwd.baseS j x p = _root_.Uniform2754.SideEval.base j x p := by
  unfold Fwd.baseS _root_.Uniform2754.SideEval.base
  dsimp only
  split_ifs with h1 h2
  · rw [lgEq 12 _ (by omega)]
  · rfl
  · rfl

/-! ### The interval start mod 2049 -/

theorem startModZ (j i x d : ℕ) (hj : j ≤ 10) (y k : ℤ)
    (hy : y = (((2*x+1)*2^(10-j)+d : ℕ):ℤ) + 2049*k) :
    intervalStart y (j,(x:ℤ)) i % 2049 =
      (((phase d i + (2049-Wide.areaSpan j i)) % 2049 : ℕ):ℤ) := by
  have _root_.Uniform2754.SideEval.base := startMod j i x d hj
  have e : intervalStart y (j,(x:ℤ)) i =
      intervalStart (((2*x+1)*2^(10-j)+d : ℕ):ℤ) (j,(x:ℤ)) i - 2049*(2^i*k) := by
    subst hy
    simp only [intervalStart,size]
    ring
  rw [e,← _root_.Uniform2754.SideEval.base]
  generalize intervalStart (((2*x+1)*2^(10-j)+d : ℕ):ℤ) (j,(x:ℤ)) i = a
  generalize (2:ℤ)^i*k = K
  omega

theorem massDigitZ (L j i x d : ℕ) (hj : j ≤ 10) (y : ℤ)
    (st : intervalStart y (j,(x:ℤ)) i % 2049 =
      (((phase d i + (2049-Wide.areaSpan j i)) % 2049 : ℕ):ℤ)) :
    let a := (phase d i + (2049-Wide.areaSpan j i)) % 2049
    layerMass (11+i-j) (intervalStart y (j,(x:ℤ)) i) ((L:ℤ)*size i) =
      (L*2^i+1)*Wide.areaQuot j i +
        (min (L*2^i+1-a) (Wide.areaSpan j i) + min (L*2^i+1) (a+Wide.areaSpan j i-2049)) := by
  intro a
  have hs := Uniform2754.SideEval.Wide.spanLt j i
  have ha : a < 2049 := Nat.mod_lt _ (by decide)
  have n : 11+i-j = 11-j+i := by omega
  simp only [layerMass,countHits,n,size]
  have sp : ((2:ℤ)^(11-j+i)) % 2049 = ((Wide.areaSpan j i : ℕ):ℤ) := by
    unfold Wide.areaSpan; push_cast; rfl
  have qt : (2:ℕ)^(11-j+i) / 2049 = Wide.areaQuot j i := rfl
  rw [sp,st,qt,if_neg (by omega)]
  have tn : ((L:ℤ)*2^i+1).toNat = L*2^i+1 := by
    rw [show ((L:ℤ)*2^i+1) = ((L*2^i+1 : ℕ):ℤ) by push_cast; rfl]; rfl
  rw [tn]
  generalize L*2^i = N at *
  push_cast
  congr 1
  omega

theorem endsDigitZ (L j i x d : ℕ) (hj : j ≤ 10) (y : ℤ)
    (st : intervalStart y (j,(x:ℤ)) i % 2049 =
      (((phase d i + (2049-Wide.areaSpan j i)) % 2049 : ℕ):ℤ)) :
    let a := (phase d i + (2049-Wide.areaSpan j i)) % 2049
    endCount L y (j,(x:ℤ)) i =
      2*Wide.areaQuot j i + (if (2049-a) % 2049 < Wide.areaSpan j i then 1 else 0) +
        (if (L*2^i+2049-a) % 2049 < Wide.areaSpan j i then 1 else 0) := by
  intro a
  have hs := Uniform2754.SideEval.Wide.spanLt j i
  have ha : a < 2049 := Nat.mod_lt _ (by decide)
  have n : 11+i-j = 11-j+i := by omega
  simp only [endCount,residueCount,n,size]
  have sp : ((2:ℤ)^(11-j+i)) % 2049 = ((Wide.areaSpan j i : ℕ):ℤ) := by
    unfold Wide.areaSpan; push_cast; rfl
  have qt : (2:ℕ)^(11-j+i) / 2049 = Wide.areaQuot j i := rfl
  rw [sp,qt]
  have c1 : (0-intervalStart y (j,(x:ℤ)) i) % 2049 = (((2049-a) % 2049 : ℕ):ℤ) := by
    have := Int.emod_emod_of_dvd (intervalStart y (j,(x:ℤ)) i) (dvd_refl (2049:ℤ))
    omega
  have c2 : ((L:ℤ)*2^i-intervalStart y (j,(x:ℤ)) i) % 2049 =
      (((L*2^i+2049-a) % 2049 : ℕ):ℤ) := by
    have := Int.emod_emod_of_dvd (intervalStart y (j,(x:ℤ)) i) (dvd_refl (2049:ℤ))
    have e : (L:ℤ)*2^i = ((L*2^i : ℕ):ℤ) := by push_cast; ring
    rw [e]
    generalize L*2^i = N at *
    omega
  rw [c1,c2]
  simp only [Nat.cast_lt]
  split_ifs <;> omega

/-! ### The packed counts for a vector of distances -/

variable {w n : ℕ} {dist : ℕ → ℕ}

theorem residDEq (hw : 17 ≤ w) (hd : ∀ q < n, dist q ≤ 2048) (i : ℕ) :
    Fwd.residD w n (vec w n dist) i = vec w n (fun q => phase (dist q) i) := by
  induction i with
  | zero =>
    have e : 3074*Wide.ones w n-vec w n dist = vec w n (fun q => 3074-dist q) := by
      rw [Wide.onesEq w n (by omega),Wide.times,Wide.minus]
      all_goals try simp
      all_goals (intro q hq; have := hd q hq; omega)
    rw [Fwd.residD,e,Wide.reduceMod hw (by intros; omega)]
    apply Wide.same
    intro q hq
    have := hd q hq
    simp only [phase,pow_zero,mul_one]
    omega
  | succ i ih =>
    let f := fun q => 2*phase (dist q) i + 1024
    have lim (q) (_ : q < n) : f q < 6147 := by
      unfold f phase
      omega
    have z : 2*Fwd.residD w n (vec w n dist) i + 1024*Wide.ones w n = vec w n f := by
      rw [ih,Wide.onesEq w n (by omega),Wide.times,Wide.times,Wide.plus]
    have lim' (q) (hq : q < n) : Wide.reduceDigit (f q) < 4098 := by
      have := lim q hq
      unfold Wide.reduceDigit
      split <;> omega
    simp only [Fwd.residD,z,Wide.reduceEq hw lim,Wide.reduceMod hw lim']
    apply Wide.same
    intro q _
    rw [←Wide.phaseNext]
    unfold Wide.reduceDigit f
    split <;> omega

theorem startDEq (hw : 17 ≤ w) (hd : ∀ q < n, dist q ≤ 2048) (j i : ℕ) :
    Fwd.startD w n (vec w n dist) j i =
      vec w n (fun q => (phase (dist q) i + (2049-Wide.areaSpan j i)) % 2049) := by
  have hs := Wide.spanLt j i
  rw [Fwd.startD,residDEq hw hd,mul_comm (Wide.ones w n),spanEq,Wide.constEq hw,Wide.plus,Wide.reduceMod hw]
  intro q _
  unfold phase
  omega

theorem hitsDEq (hw : 17 ≤ w) (hd : ∀ q < n, dist q ≤ 2048) {L : ℕ} (j i : ℕ)
    (hl : L*2^i ≤ 2048) :
    Fwd.hitsD w n L (vec w n dist) j i = vec w n (fun q =>
      let a := (phase (dist q) i + (2049-Wide.areaSpan j i)) % 2049
      min (L*2^i+1-a) (Wide.areaSpan j i) + min (L*2^i+1) (a+Wide.areaSpan j i-2049)) := by
  have hs := Wide.spanLt j i
  unfold Fwd.hitsD
  rw [startDEq hw hd,spanEq]
  exact Wide.partsGen hw (fun q _ => Wide.startLt (dist q) i _) _ _ (by omega) (by omega)

theorem endsDEq (hw : 17 ≤ w) (hd : ∀ q < n, dist q ≤ 2048) {L : ℕ} (j i : ℕ)
    (hl : L*2^i ≤ 2048) :
    Fwd.endsD w n L (vec w n dist) j i = vec w n (fun q =>
      let a := (phase (dist q) i + (2049-Wide.areaSpan j i)) % 2049
      2*Wide.areaQuot j i + (if (2049-a) % 2049 < Wide.areaSpan j i then 1 else 0) +
        (if (L*2^i+2049-a) % 2049 < Wide.areaSpan j i then 1 else 0)) := by
  have hs := Wide.spanLt j i
  have lt (q : ℕ) := Wide.startLt (dist q) i (Wide.areaSpan j i)
  unfold Fwd.endsD
  dsimp only
  rw [startDEq hw hd,spanEq,quotEq,belowEqW,belowEqW,Wide.constEq hw 2049,
    Wide.minus (fun q _ => by have := lt q; omega),
    Wide.reduceMod hw (fun q _ => by omega),Wide.constEq hw (L*2^i+2049),
    Wide.minus (fun q _ => by have := lt q; omega),Wide.reduceMod hw (fun q _ => by omega),
    Wide.belowEq hw (fun _ _ => Nat.mod_lt _ (by decide)) hs,
    Wide.belowEq hw (fun _ _ => Nat.mod_lt _ (by decide)) hs,Wide.constEq hw,Wide.plus,Wide.plus]

/-- Digit `q` of `Fwd.bankD` is the area units at any stop `y q ≡ e + dist q (mod 2049)`. -/
theorem bankDEq (hw : 17 ≤ w) (hd : ∀ q < n, dist q ≤ 2048) {L : ℕ} (pos : 0 < L)
    (I E : ℕ → ℕ → ℕ) (j x : ℕ) (hj : j ≤ 10) (h : ℕ) (hl : ∀ i < h, L*2^i ≤ 2048)
    (y : ℕ → ℤ) (k : ℕ → ℤ)
    (hy : ∀ q < n, y q = (((2*x+1)*2^(10-j)+dist q : ℕ):ℤ) + 2049*k q) :
    Fwd.bankD w n L I E (vec w n dist) j h = vec w n (fun q =>
      areaUnits L h (y q) (j,(x:ℤ)) I E) := by
  induction h with
  | zero => simp [Fwd.bankD,areaUnits,Uniform2754.SideEval.Wide.vec,Alias29.Radix.encode]
  | succ i ih =>
    have li := hl i (Nat.lt_succ_self _)
    have st (q) (hq : q < n) := startModZ j i x (dist q) hj (y q) (k q) (hy q hq)
    have mass : Fwd.massD w n L (vec w n dist) j i = vec w n (fun q =>
        layerMass (11+i-j) (intervalStart (y q) (j,(x:ℤ)) i) ((L:ℤ)*size i)) := by
      rw [Fwd.massD,hitsDEq hw hd j i li,quotEq,Wide.constEq hw,Wide.plus]
      exact Wide.same fun q hq => (massDigitZ L j i x (dist q) hj (y q) (st q hq)).symm
    have ends : Fwd.endsD w n L (vec w n dist) j i = vec w n (fun q =>
        endCount L (y q) (j,(x:ℤ)) i) := by
      rw [endsDEq hw hd j i li]
      exact Wide.same fun q hq => (endsDigitZ L j i x (dist q) hj (y q) (st q hq)).symm
    have small : (L:ℤ)*size i+1 ≤ 2049 := by
      simp only [size]
      exact_mod_cast (show L*2^i+1 ≤ 2049 by omega)
    rw [Fwd.bankD,ih (fun k hk => hl k (Nat.lt_succ_of_lt hk)),mass,ends,
      Wide.minus (f := fun q => layerMass (11+i-j) (intervalStart (y q) (j,(x:ℤ)) i) ((L:ℤ)*size i))
        (g := fun q => endCount L (y q) (j,(x:ℤ)) i)
        (fun q _ => endsLe L _ _ i pos small),
      mul_comm _ (I j i),mul_comm _ (E j i),Wide.times,Wide.times,Wide.plus,Wide.plus]
    refine Wide.same fun q _ => ?_
    simp only [areaUnits,sum_range_succ]
    ring

/-! ### The units of the blocks at an endpoint -/

theorem unitsLeZ (s : Fwd.Sweep) (j x d : ℕ) (hj : j ≤ 10) (pos : 0 < s.L)
    (y : ℤ) (st : ∀ i, intervalStart y (j,(x:ℤ)) i % 2049 =
      (((phase d i + (2049-Wide.areaSpan j i)) % 2049 : ℕ):ℤ)) :
    ∀ h', (∀ i < h', s.L*2^i ≤ 2048) →
      areaUnits s.L h' y (j,(x:ℤ)) s.I s.E ≤ s.unitBound j h' := by
  intro h' lay
  induction h' with
  | zero => simp [areaUnits,Fwd.Sweep.unitBound]
  | succ i ih =>
    rw [areaUnits,sum_range_succ,Fwd.Sweep.unitBound]
    have li := lay i (Nat.lt_succ_self _)
    refine Nat.add_le_add ?_ ?_
    · simpa [areaUnits] using ih (fun k hk => lay k (Nat.lt_succ_of_lt hk))
    have mass := massDigitZ s.L j i x d hj y (st i)
    have ends := endsDigitZ s.L j i x d hj y (st i)
    have small : (s.L:ℤ)*size i+1 ≤ 2049 := by
      simp only [size]
      exact_mod_cast (show s.L*2^i+1 ≤ 2049 by omega)
    have le := endsLe s.L y (j,(x:ℤ)) i pos small
    dsimp only at mass ends le ⊢
    generalize layerMass (11+i-j) _ _ = M at mass le ⊢
    generalize endCount _ _ _ _ = C at ends le ⊢
    have mb : M ≤ (s.L*2^i+1)*(Fwd.areaQuot j i+1) := by
      rw [mass,quotEq]
      generalize (phase d i + (2049 - Wide.areaSpan j i)) % 2049 = a
      generalize s.L*2^i = N
      generalize Wide.areaQuot j i = q
      have : min (N+1-a) (Wide.areaSpan j i) + min (N+1) (a+Wide.areaSpan j i-2049) ≤ N+1 := by
        have := Wide.spanLt j i
        omega
      nlinarith
    calc (M-C)*s.I j i + C*s.E j i
        ≤ M*s.I j i + M*s.E j i :=
          Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) (Nat.mul_le_mul_right _ le)
      _ = M*(s.I j i+s.E j i) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ mb

theorem distRVec (s : Fwd.Sweep) (hw : 17 ≤ s.w) (hR : s.D*s.NR ≤ 4098) {ρ : ℕ} (hρ : ρ < s.D) :
    s.distR ρ = vec s.w s.NR (fun q => (ρ + s.D*q) % 2049) := by
  unfold Fwd.Sweep.distR
  rw [Wide.constEq hw ρ,distancesEq _ _ (by omega),Wide.times,Wide.plus,Wide.reduceMod hw]
  · rfl
  intro q hq
  have : s.D*q + s.D ≤ s.D*s.NR := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hq
  simp only [id_eq]
  omega

theorem bankAtEq (s : Fwd.Sweep) {j ρ : ℕ} (hj : j ≤ 10) (hρ : ρ < 16) :
    s.bankAt j ρ = s.bankR j ρ := by
  interval_cases j <;> interval_cases ρ <;> rfl

theorem staticBound (s : Fwd.Sweep) (ok : s.staticOK = true) {j : ℕ} (hj : j ≤ 10) :
    s.unitBound j s.h < 2^s.w := by
  have := List.all_eq_true.mp ok j (List.mem_range.mpr (by omega))
  exact Nat.blt_eq.mp this

/-- Digit `b` of `unitsAt e` is the area units of block `b` at the endpoint `e`. -/
theorem unitsAtVec (s : Fwd.Sweep) (hw : 17 ≤ s.w) (hD : 0 < s.D) (hD16 : s.D ≤ 16)
    (hR : s.D*s.NR ≤ 4098) (hL : 0 < s.L) (lay : ∀ i < s.h, s.L*2^i ≤ 2048)
    (stat : s.staticOK = true) {e : ℕ} (he : 0 < e) (he' : e < 2048) :
    s.unitsAt e = vec s.w s.S (fun b => areaUnits s.L s.h (((s.Y0 + b*s.D : ℕ)):ℤ)
      ((_root_.Uniform2754.SideEval.decode e).1,((_root_.Uniform2754.SideEval.decode e).2:ℤ))
        s.I s.E) ∧
    ∀ b < s.S, areaUnits s.L s.h (((s.Y0 + b*s.D : ℕ)):ℤ)
      ((_root_.Uniform2754.SideEval.decode e).1,((_root_.Uniform2754.SideEval.decode e).2:ℤ))
        s.I s.E < 2^s.w := by
  have hdec := decodeSEq (b := e) (by omega)
  set j := (_root_.Uniform2754.SideEval.decode e).1 with hjdef
  set x := (_root_.Uniform2754.SideEval.decode e).2 with hxdef
  have hj : j ≤ 10 := Nat.sub_le _ _
  have hend : (2*x+1)*2^(10-j) = e := decodeBack he he'
  unfold Fwd.Sweep.unitsAt
  dsimp only
  rw [hdec]
  set c := (s.Y0+2049-e) % 2049 with hc
  have c2048 : c ≤ 2048 := by omega
  have hρ : c % s.D < s.D := Nat.mod_lt _ hD
  set A := c / s.D with hA
  have hcA : c = s.D*A + c % s.D := (Nat.div_add_mod c s.D).symm
  rw [bankAtEq s hj (by omega),Fwd.Sweep.bankR,distRVec s hw hR hρ]
  let dist := fun q => (c % s.D + s.D*q) % 2049
  let y : ℕ → ℤ := fun q => if A ≤ q then (((s.Y0 + (q-A)*s.D : ℕ)):ℤ) else ((e + dist q : ℕ):ℤ)
  let k : ℕ → ℤ := fun q => if A ≤ q then (((s.Y0 + (q-A)*s.D : ℕ):ℤ) - (e + dist q : ℕ))/2049
    else 0
  have hy : ∀ q < s.NR, y q = (((2*x+1)*2^(10-j)+dist q : ℕ):ℤ) + 2049*k q := by
    intro q _
    rw [hend]
    simp only [y,k]
    split
    · rename_i hq
      have t : (q-A)*s.D + c = c % s.D + s.D*q := by
        have e1 : s.D*q = s.D*A + (q-A)*s.D := by
          rw [mul_comm (q-A),← Nat.mul_add]; congr 1; omega
        omega
      simp only [dist]
      generalize (q-A)*s.D = T at t
      omega
    · simp
  have hd : ∀ q < s.NR, dist q ≤ 2048 := fun q _ => by simp only [dist]; omega
  rw [bankDEq hw hd hL s.I s.E j x hj s.h lay y k hy,← Wide.vecDigit]
  have hf : ∀ q < s.NR, areaUnits s.L s.h (y q) (j,(x:ℤ)) s.I s.E < 2^s.w := by
    intro q hq
    refine lt_of_le_of_lt ?_ (staticBound s stat hj)
    refine unitsLeZ s j x (dist q) hj hL (y q) (fun i => startModZ j i x (dist q) hj (y q) (k q)
      (hy q hq)) s.h lay
  have hAS : ∀ b < s.S, b + A < s.NR := by
    intro b hb
    have : A ≤ 2048 / s.D := Nat.div_le_div_right c2048
    unfold Fwd.Sweep.NR
    omega
  have yb : ∀ b < s.S, y (b+A) = ((s.Y0 + b*s.D : ℕ):ℤ) := fun b _ => by
    simp only [y,if_pos (show A ≤ b + A by omega),show b + A - A = b by omega]
  refine ⟨Wide.same fun b hb => ?_,fun b hb => yb b hb ▸ hf (b+A) (hAS b hb)⟩
  rw [Win.Area.digitShr,Wide.digitVec hf (hAS b hb),yb b hb]

/-- Digit `b` of `unitsAt e` is the area units of block `b`. -/
theorem unitsAtDigit (s : Fwd.Sweep) (hw : 17 ≤ s.w) (hD : 0 < s.D) (hD16 : s.D ≤ 16)
    (hR : s.D*s.NR ≤ 4098) (hL : 0 < s.L) (lay : ∀ i < s.h, s.L*2^i ≤ 2048)
    (stat : s.staticOK = true) {e : ℕ} (he : 0 < e) (he' : e < 2048) {b : ℕ} (hb : b < s.S) :
    digit s.w b (s.unitsAt e) = areaUnits s.L s.h (((s.Y0 + b*s.D : ℕ)):ℤ)
      ((_root_.Uniform2754.SideEval.decode e).1,((_root_.Uniform2754.SideEval.decode e).2:ℤ))
        s.I s.E := by
  obtain ⟨v,bd⟩ := unitsAtVec s hw hD hD16 hR hL lay stat he he'
  rw [v,Wide.digitVec bd hb]

#print axioms bankDEq
#print axioms unitsAtVec
end Stem.Layout.Backward
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
