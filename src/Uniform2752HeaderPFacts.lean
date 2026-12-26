import Uniform2754Header
import Uniform2754HeaderPHeader
import Uniform2754HeaderPForecast
import Uniform2754HeaderPAllowance
import Uniform2752FinalPForecast

/-! Statement and proofs; built by the lead before landing.

Adapted from oldwork Uniform2754HeaderPFacts.lean; changes: (1) the old file only stated `Facts P`; this file adds the
scale lemmas `factor0_scale`, `billTop_scale` and the instance `facts P : Facts P` for EVERY scan point `P`;
(2) `import Uniform2752FinalPForecast` (landed) and `import Uniform2754Header`; (3) the structure `Facts` is unchanged field by field;
no `2753` name occurs in the old file, so nothing was renamed to `2752`.

Fields of `Facts P` (old theorem -> where the proof comes from):
* `eq_cap`: landed `Draw2754P.eq_cap P k` (Uniform2752FinalPForecast), stated with `(P.K/4379)*U2754.factor0`; `factor0_scale` converts it
  to `U2754P.factor0 P`.
* `header_forecast`: landed `Draw2754P.header_forecast P` (same file), bound `(P.K/4379)*(157263/10^12)`; exact match.
* `aggregate`: NEW (not landed): old `U2754.aggregate` (Uniform2754Header.lean) times `P.K/4379`, via `factor0_scale`.
* `rest`: NEW: the kernel-decided bound `factor0 * ((mult 0 + mult 1 + mult 2) * rest) <= 543` (copied from the proof of old
  `U2754.aggregate`) times `P.K/4379`.
* `charge`: NEW: old `U2754.charge` (Uniform2754Header.lean) times `P.K/4379`, via `billTop_scale` (`accTop P * 4379 = accTop(4379) * P.K`).
`facts P` is built only from landed lemmas and the old Header theorems, so it holds at every `P`, in particular at K = 5713 = 29*197
(`InScanH 5713 P` is not needed and not assumed).

Constants that became functions of `P`: `factor0`, `billTop`, `accTop`, `unitCap`, the scale `P.K/4379`. Literals that stay:
`4379` (reference point), `157263/10^12`, `157892`, `543`, `157349`, `250/251`, the tree/price data of the 2,754 line.

Named hypotheses: none in `Facts`/`facts` beyond the per-field binders (`r in tightTable`, `Zm <= V <= Z`, the read bound of
`header_forecast`); in particular no P-scaled budget and no acceptance-interval hypothesis (CandidateObligations items 1 and 15
are used only where a later module takes `InScanH H P`).

Joint satisfiability: at `P.K = 4379` every field is the old theorem verbatim; `point2752` (K = 5713) is an admissible `P`. -/

set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Draw2754P.HeaderP
open Short2755 Short2755.Primary.RootGame.CountCert
open Short2755.Primary Short2755.Windows Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.Load Short2755.Primary.RootGame.Distinct
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset AllRows Gain
open _root_.Short2755.Primary.Grid.Join.Measure
open Moment CellChoice.Prefix Distinct Census Batch
open _root_.Alias29.U2754.Digest ShrincsGolfCandidate.CodeW
open _root_.Alias29.Header.Price
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000

/-- The numeric facts of the header layer at the point `P`.  Each field is the statement of
one old theorem with the draw scale replaced by `P.K / 4379` and the old literals replaced
by the point-dependent quantities. -/
structure Facts (P : _root_.Alias29.U2754.DigestP.Point) : Prop where
  /-- Old `Allowance.eq_cap`. -/
  eq_cap : ∀ k : Fin 3, (npos k : ℚ) * Draw2754P.unitCap P k =
    (_root_.Alias29.Header.Price.U2754P.factor0 P * (250/251) / 10^12) *
      _root_.Alias29.Header.Price.mult k
  /-- Old `HeaderForecast.header_forecast`. -/
  header_forecast : ∀ (I K : Type) [Fintype I] [Fintype K]
    (w : Row), w ∈ tightTable → ∀ (ν : Law K) (m : K → Mask (Fin 512))
    (t : K → _root_.Alias29.U2754.DigestP.Carry P)
    (μ : Law I) (y : Place → I → ℚ),
    (∀ j, μ.ev (y j) ≤ ν.ev fun k =>
      batch (Draw2754P.conditionalDraw P (m k) (t k)) (Draw2754P.readHeader P (m k) j)
        (2^40+w.cap) (fun _ => 0) default) →
    μ.ev (sumAt y) ≤ ((P.K : ℚ) / 4379) * (157263/10^12)
  /-- Old `Header.aggregate`. -/
  aggregate : ∀ (r : Row), r ∈ tightTable → ∀ {V : ℚ}, Zm ≤ V → V ≤ Z →
    ∀ (f : Fin 3 → ℕ → ℚ), (∀ k j, 98 < j → f k j ≤ 1) →
    (∀ k j, j ≤ 98 → f k j ≤ _root_.Alias29.Header.Price.raw k j) →
    _root_.Alias29.Header.Price.U2754P.factor0 P *
      (∑ k : Fin 3, _root_.Alias29.Header.Price.mult k *
        Distinct.single (Reweighted.rate V k) (f k) (2^40+r.cap) 0) ≤
      ((P.K : ℚ) / 4379) * 157892
  /-- The first bound inside the proof of old `Header.aggregate`. -/
  rest : _root_.Alias29.Header.Price.U2754P.factor0 P *
      ((_root_.Alias29.Header.Price.mult 0 + _root_.Alias29.Header.Price.mult 1 +
        _root_.Alias29.Header.Price.mult 2) * _root_.Alias29.Header.Price.rest) ≤
    ((P.K : ℚ) / 4379) * 543
  /-- Old `Header.charge`, cast to the rationals. -/
  charge : ∀ r : Row, r ∈ tightTable →
    (_root_.Alias29.Header.Price.U2754P.billTop P r : ℚ) <
      ((P.K : ℚ) / 4379) * 157349 * (_root_.Alias29.Header.Price.billBot : ℚ)


theorem factor0_scale (P : _root_.Alias29.U2754.DigestP.Point) :
    _root_.Alias29.Header.Price.U2754P.factor0 P =
      (P.K : ℚ) / 4379 * _root_.Alias29.Header.Price.U2754.factor0 := by
  unfold _root_.Alias29.Header.Price.U2754P.factor0 _root_.Alias29.Header.Price.U2754P.accTop
    _root_.Alias29.Header.Price.U2754.factor0 _root_.Alias29.Header.Price.U2754.accTop
  push_cast
  ring

theorem billTop_scale (P : _root_.Alias29.U2754.DigestP.Point) (r : Row) :
    (_root_.Alias29.Header.Price.U2754P.billTop P r : ℚ) =
      (P.K : ℚ) / 4379 * (_root_.Alias29.Header.Price.U2754.billTop r : ℚ) := by
  unfold _root_.Alias29.Header.Price.U2754P.billTop _root_.Alias29.Header.Price.U2754P.accTop
    _root_.Alias29.Header.Price.U2754.billTop _root_.Alias29.Header.Price.U2754.accTop
  push_cast
  ring

theorem K_pos (P : _root_.Alias29.U2754.DigestP.Point) : (0 : ℚ) < (P.K : ℚ) / 4379 := by
  have h : 0 < P.K := Nat.mul_pos (by norm_num) P.hpos
  have h' : (0 : ℚ) < (P.K : ℚ) := Nat.cast_pos.mpr h
  positivity

/-- Every field of `Facts P` holds at every scan point `P`, in particular at K = 5713. -/
theorem facts (P : _root_.Alias29.U2754.DigestP.Point) : Facts P := by
  have hs : (0 : ℚ) ≤ (P.K : ℚ) / 4379 := (K_pos P).le
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k
    have e := _root_.Short2755.Primary.RootGame.Alias29.Draw2754P.eq_cap P k
    rw [factor0_scale]
    linear_combination e
  · intro I K _ _ w hw ν m t μ y h
    exact _root_.Short2755.Primary.RootGame.Alias29.Draw2754P.header_forecast P w hw ν m t μ y h
  · intro r hr V hl hu f hc h
    have e := _root_.Alias29.Header.Price.U2754.aggregate r hr hl hu f hc h
    rw [factor0_scale]
    calc _ = (P.K : ℚ) / 4379 * (_root_.Alias29.Header.Price.U2754.factor0 *
          ∑ k : Fin 3, _root_.Alias29.Header.Price.mult k *
            Distinct.single (Reweighted.rate V k) (f k) (2^40+r.cap) 0) := by ring
      _ ≤ (P.K : ℚ) / 4379 * 157892 := mul_le_mul_of_nonneg_left e hs
  · have e : _root_.Alias29.Header.Price.U2754.factor0 *
        ((_root_.Alias29.Header.Price.mult 0 + _root_.Alias29.Header.Price.mult 1 +
          _root_.Alias29.Header.Price.mult 2) * _root_.Alias29.Header.Price.rest) ≤ 543 := by
      decide +kernel
    rw [factor0_scale]
    calc _ = (P.K : ℚ) / 4379 * (_root_.Alias29.Header.Price.U2754.factor0 *
          ((_root_.Alias29.Header.Price.mult 0 + _root_.Alias29.Header.Price.mult 1 +
            _root_.Alias29.Header.Price.mult 2) * _root_.Alias29.Header.Price.rest)) := by ring
      _ ≤ (P.K : ℚ) / 4379 * 543 := mul_le_mul_of_nonneg_left e hs
  · intro r hr
    have e : (_root_.Alias29.Header.Price.U2754.billTop r : ℚ) <
        157349 * (_root_.Alias29.Header.Price.billBot : ℚ) := by
      exact_mod_cast _root_.Alias29.Header.Price.U2754.charge r hr
    rw [billTop_scale]
    calc _ < (P.K : ℚ) / 4379 * (157349 * (_root_.Alias29.Header.Price.billBot : ℚ)) :=
          mul_lt_mul_of_pos_left e (K_pos P)
      _ = _ := by ring

#print axioms factor0_scale
#print axioms billTop_scale
#print axioms facts
end
end Short2755.Primary.RootGame.Alias29.Draw2754P.HeaderP
