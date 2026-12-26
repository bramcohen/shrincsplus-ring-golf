import Uniform2752FinalPJoinedOffset
import Uniform2752FinalPWindowOffsetAdd
import Uniform2752FinalPFunded
import Uniform2752FinalPWindowOffset
import Uniform2752FinalPWindowSched
import Uniform2754HeaderPScale
import Uniform2754HeaderPForecast
import Uniform2754DrawPReplay
import Alias29Physical
import Alias29ExternalFees

/-! Statement and proofs; built by the lead before landing.

Module 3 of the additive chain. ADAPTED from `fromDrawsOffset` and `joinedOffset` (Uniform2752FinalPJoinedOffset.lean, on
main), calling `windowOffsetAdd` (Uniform2752FinalPWindowOffsetAdd.lean) where the old proof called `windowOffset`. Namespace
`Short2755.Primary.RootGame.Alias29.Draw2754P`, scan point `P : DigestP.Point` (`P.K = 29*P.h`).

Changes against `fromDrawsOffset`/`joinedOffset`: the data `f` is replaced by a scalar `F : ℚ`; the hypotheses `hf0`, `hF'` and
`billL` are replaced by the single additive hypothesis, at the window level (tape law, `liftScore x P`),
`hA : diagonal t.tape.toLaw (lit (cutoff P) (liftScore x P))/(4*((cutoff P)/2^127)) <= r*(F*L)/(10^6*2^127)`.
The step `billB` is deleted: it served only `billL`/`windowOffset`; `regular` is UNCHANGED and still uses the bill bound
(`reg`, via `bill_scale`, `mix.ordinary`, `g.rescale ... directFee`). `L` stays data (as in `availableOff`). `joinedOffsetAdd`
keeps the header forecast `hF` (with `R`) of `joinedOffset`. Conclusion as in `fromDrawsOffset`:
`t.tape.ev t.tape.mx <= Alt131.c + availableOff P dOff F L cap heavy lin w r/2^127`. `hv`, `low`, `edge`, `he`, `p`, `pay`
are as in `fromDrawsOffset`.

Why `hF'`/`billL` are gone (A26): the multiplicative share `(1-f)*ev(bill)/2^127 <= ev(rest)` is false when the law puts all
mass on loads <= 2b (rest = 0, bill > 0); the additive diagonal bound needs no lower bound on `rest`.

DISCHARGE of `hA` from `Mixture.covers` (Alias29Conditional.lean:57): does NOT follow. `Mixture.covers` bounds
`sum_j ev f(x j i) <= sum rate*(b i).value f` for `f >= 0`, `f 0 = 0`, but `Block` gives only `(b i).best` (value of the fee) and
`(b i).mean` (value of the id), nothing for `f = cut(b,.)^2/2^254`. A block-level fact that would discharge it:
value of `cut(b,.)^2/(4b)` per block `<= ` the matching share of `F*L/(10^6*2^127)`. So `hA` stays a NAMED hypothesis.

Constants that became functions of `P`: as in `fromDraws`. Literals unchanged: `380688`, `2^40`, `2^127`, `10^6`, `2/10^16`,
`512`, `Alt131.c`, the nine rows; `cap heavy lin` stay parameters.

Named hypotheses and 5713 status (neither is acceptance-interval item 1 or 15): (a) `total`, `hd`, the `nu`-law data as in
`fromDraws`; `1 <= r` from `windowRows`; (b) data supplied by the consumer: `dOff`, `F`, `L`, `hdPos`, plus `mean`, `regular`,
`high`, `R`, `R0` as before; (c) open facts no existing lemma proves at K = 5713: `hdb : dOff <= cutoff P`, `hA` (block-level
fact above), and the header forecast `hF` of `joinedOffsetAdd`.

Joint satisfiability: `dOff = cutoff P` gives `0 < dOff <= cutoff P`, and `hA` holds with `r*(F*L)/(10^6*2^127)` taken as the
diagonal term itself (as for `windowOffsetAdd`); the remaining hypotheses are those of `fromDraws`/`joined`. -/

set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Draw2754P
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset AllRows Gain
open _root_.Short2755.Primary.Grid.Join.Measure
open Moment CellChoice.Prefix Distinct Census Batch
open _root_.Alias29.U2754.Digest ShrincsGolfCandidate.CodeW
noncomputable section
set_option maxHeartbeats 90000000
set_option maxRecDepth 90000
set_option exponentiation.threshold 100000
variable {B I K : Type} [Fintype B] [Fintype I] [Fintype K]

theorem fromDrawsOffsetAdd (P : _root_.Alias29.U2754.DigestP.Point) (cap heavy lin dOff F L : ℚ)
    {q : ℕ} (t : Trial I q) {w : Row} {r : ℚ} (h : (w,r) ∈ AllRows.rows)
    (low : 380688 ≤ q) (edge : w.lo ≤ q ∨ w = tightG)
    (x : Place → I → ℚ) {a d : ℚ} (total : a+d ≤ cap) (hd : d ≤ heavy)
    (hdPos : 0 < dOff) (hdb : dOff ≤ cutoff P)
    (hA : diagonal t.tape.toLaw (lit (cutoff P) (liftScore x P))/(4*((cutoff P)/2^127)) ≤ r*(F*L)/(10^6*2^127))
    (nn : ∀ j i, 0 ≤ x j i) (ν : Law K) (m : K → Mask (Fin 512))
    (g : Load.Grid B) (localLaw : Load.TableLaw g)
    (carry : K → _root_.Alias29.U2754.DigestP.Carry P)
    (ordinary : replay P localLaw w ν m t.tape.toLaw x carry)
    (mean : ratio P*g.sumFee Load.linearFee ≤ lin/10^6)
    (other : I → ℚ) (z reserve : ℚ) (hz : z ≤ r*reserve)
    (point : ∀ i, t.tape.mx i ≤ max Alt131.c ((∑ j, liftScore x P j i)/2^127) + z/2^127 + other i)
    (regular : ratio P*g.sumFee Load.directFee + reserve ≤ a/10^6)
    (c : Load.Charges) (high : ratio P*(c.pooledCost + 2/10^16) ≤ d/10^6)
    (big : Load.HighLaw c) (y : Place → I → ℚ)
    (large : ∀ j, t.tape.toLaw.ev (y j) ≤ ν.ev fun k =>
      batch (conditionalDraw P (m k) (carry k)) (big.readAt m k j)
        (2^40+w.cap) (fun _ => 0) default)
    (excess : t.tape.ev other ≤ t.tape.ev (sumAt (liftScore y P))/2^127 + Cap.F w)
    (he : t.tape.ev (terminalCost t.count.n w t.earlyScore) ≤ q*PrefixMean.fee w)
    (p : ℚ) (pay : p ≤ t.tape.cost q + t.tape.ev (terminalCost t.count.n w t.earlyScore)) :
    t.tape.ev t.tape.mx ≤ Alt131.c + availableOff P dOff F L cap heavy lin w r/2^127 := by
  let old : K → _root_.Alias29.Digest.Carry := fun _ _ _ _ _ _ => 0
  have hw : w ∈ tightTable := by
    change w ∈ AllRows.rows.map Prod.fst
    exact List.mem_map.mpr ⟨(w,r), h, rfl⟩
  have h1 := (windowRows w r h).1
  have hr := zero_le_one.trans h1
  have l := (replay_iff P localLaw w ν m _ _ carry old).mp ordinary
  have u : big.Replay w ν m old t.tape.toLaw y := by
    have e : ∀ k, conditionalDraw P (m k) (carry k) = Load.conditionalDraw (m k) (old k) :=
      fun k => same_draw P (m k) (carry k) (old k)
    intro j
    have hj := large j
    simp only [e] at hj
    exact hj
  have marg := localLaw.marginal w ν m t.tape.toLaw x l
  let mix := g.mixture w ν m t.tape.toLaw x hw marg
  have first : t.tape.ev (sumAt (liftScore x P)) ≤ r*lin/10^6 := by
    rw [sum_scale,mul_div_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left (mix.ordinaryMean.trans
      (g.rescale w r h Load.linearFee Load.linearNN)) (ratio_pos P).le) ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left mean hr
  have reg : t.tape.ev (bill (cutoff P) (liftScore x P)) + z ≤ r*a/10^6 := by
    rw [bill_scale,mul_div_assoc]
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (mix.ordinary.trans
      (g.rescale w r h Load.directFee Load.directNN)) (ratio_pos P).le) hz) ?_
    rw [mul_left_comm (ratio P),←mul_add]
    exact mul_le_mul_of_nonneg_left regular hr
  have heavyB : t.tape.ev other ≤ r*r*d/10^6/2^127 + Cap.F w := by
    refine excess.trans (add_le_add_left (div_le_div_of_nonneg_right ?_ (by positivity)) _)
    rw [sum_scale,mul_div_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left ((big.aggregate w ν m old _ _ u).trans
      (c.total w r h hw ν m)) (ratio_pos P).le) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left high (mul_nonneg hr hr))
    rw [mul_left_comm (r*r),mul_add (r*r)]
    exact mul_le_mul_of_nonneg_left (add_le_add_right
      (le_mul_of_one_le_left (by norm_num) (by nlinarith)) _) (ratio_pos P).le
  have joint := Reweighted.tape t.tape.toLaw ν (lit width x) w hw Census.tier
    (fun k => (m k).allowed) (fun k => (m k).weight) (g.test Load.LocalLaw.clipper) (fun k => (m k).limits)
    (fun k u => census u _ _ _ _ (m k).hx (m k).ha (m k).hb (m k).hc (m k).hd)
    (g.good _ Load.LocalLaw.pos) (fun k => (m k).law) (fun k => (m k).exactRate)
    (marg _ Load.LocalLaw.zero Load.LocalLaw.pos) (fun j l' ne => (localLaw.binary _ _ _ _ _ l j l' ne).le)
  exact windowOffsetAdd P cap heavy lin dOff F L t.tape.toLaw (liftScore x P) h1 total hd hdPos hdb hA
    (fun j i => mul_nonneg (ratio_pos P).le (nn j i)) first (joint_scale _ _ P joint) t.tape.mx other z
    point reg heavyB

theorem joinedOffsetAdd (P : _root_.Alias29.U2754.DigestP.Point) (cap heavy lin dOff F L R : ℚ)
    (R0 : 0 ≤ R)
    {q : ℕ} (t : Trial I q) {w : Row} {r : ℚ} (h : (w,r) ∈ AllRows.rows)
    (low : 380688 ≤ q) (edge : w.lo ≤ q ∨ w = tightG)
    (x : Place → I → ℚ) {a d : ℚ} (total : a+d ≤ cap) (hd : d ≤ heavy)
    (hdPos : 0 < dOff) (hdb : dOff ≤ cutoff P)
    (hA : diagonal t.tape.toLaw (lit (cutoff P) (liftScore x P))/(4*((cutoff P)/2^127)) ≤ r*(F*L)/(10^6*2^127))
    (nn : ∀ j i, 0 ≤ x j i) (ν : Law K) (m : K → Mask (Fin 512))
    (g : Load.Grid B) (localLaw : Load.TableLaw g)
    (carry : K → _root_.Alias29.U2754.DigestP.Carry P)
    (ordinary : replay P localLaw w ν m t.tape.toLaw x carry)
    (mean : ratio P*g.sumFee Load.linearFee ≤ lin/10^6)
    (regular : ratio P*g.sumFee Load.directFee + R ≤ a/10^6)
    (c : Load.Charges) (high : ratio P*(c.pooledCost + 2/10^16) ≤ d/10^6)
    (big : Load.HighLaw c) (y : Place → I → ℚ)
    (large : ∀ j, t.tape.toLaw.ev (y j) ≤ ν.ev fun k =>
      batch (conditionalDraw P (m k) (carry k)) (big.readAt m k j)
        (2^40+w.cap) (fun _ => 0) default)
    (e : Place → I → ℚ)
    (hF : ∀ y' : Place → I → ℚ, (∀ j, t.tape.ev (y' j) ≤ ν.ev fun k =>
        batch (conditionalDraw P (m k) (carry k)) (readHeader P (m k) j)
          (2^40+w.cap) (fun _ => 0) default) → t.tape.ev (sumAt y') ≤ R)
    (hdr : ∀ j, t.tape.ev (e j) ≤ ν.ev fun k =>
      batch (conditionalDraw P (m k) (carry k)) (readHeader P (m k) j)
        (2^40+w.cap) (fun _ => 0) default)
    (point : ∀ i, t.tape.mx i ≤ max Alt131.c (sumAt (liftScore x P) i / 2^127) +
      (sumAt (liftScore y P) i + sumAt e i)/2^127)
    (he : t.tape.ev (terminalCost t.count.n w t.earlyScore) ≤ q*PrefixMean.fee w)
    (p : ℚ) (pay : p ≤ t.tape.cost q + t.tape.ev (terminalCost t.count.n w t.earlyScore)) :
    t.tape.ev t.tape.mx ≤ Alt131.c + availableOff P dOff F L cap heavy lin w r/2^127 := by
  have hw : w ∈ tightTable := by
    change w ∈ AllRows.rows.map Prod.fst
    exact List.mem_map.mpr ⟨(w,r),h,rfl⟩
  let other := fun i => (sumAt (liftScore y P) i + sumAt e i - R)/2^127
  refine fromDrawsOffsetAdd P cap heavy lin dOff F L t h low edge x total hd hdPos hdb hA nn ν m g localLaw carry ordinary mean other
    R R (le_mul_of_one_le_left R0 (windowRows w r h).1)
    ?_ regular c high big y large ?_ he p pay
  · intro i
    refine (point i).trans_eq ?_
    unfold other sumAt
    ring
  have b : t.tape.ev (sumAt e) ≤ R := hF e hdr
  unfold other
  rw [RootGame.div,RootGame.sub,RootGame.add,RootGame.const]
  linarith only [b,External.fire_nonneg w hw]

#print axioms fromDrawsOffsetAdd
#print axioms joinedOffsetAdd
end
end Short2755.Primary.RootGame.Alias29.Draw2754P
