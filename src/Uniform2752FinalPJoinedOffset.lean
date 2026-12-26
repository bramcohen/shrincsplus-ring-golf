import Uniform2752FinalPFunded
import Uniform2752FinalPWindowOffset
import Uniform2752FinalPWindowSched
import Uniform2754HeaderPScale
import Uniform2754HeaderPForecast
import Uniform2754DrawPReplay
import Alias29Physical
import Alias29ExternalFees

/-! Statement and proofs; built by the lead before landing.

Module 2 of the window-twin chain. NO old counterpart exists: the offset design is new. ADAPTED from the landed
`Draw2754P.fromDraws` and `Draw2754P.joined` (Uniform2752FinalPJoined.lean), calling `windowOffset` and `availableOff`
(Uniform2752FinalPWindowOffset.lean) instead of `window` and `available`. Namespace
`Short2755.Primary.RootGame.Alias29.Draw2754P`, scan point `P : DigestP.Point` (`P.K = 29*P.h`).

* `fromDrawsOffset`, `joinedOffset`: copies of `fromDraws`, `joined` with ONLY these changes: new parameters `dOff f L : ℚ`;
  new hypotheses `hdPos : 0 < dOff`, `hdb : dOff <= cutoff P`, `hf0 : 0 <= f`,
  `hF' : (1-f)*ev(bill (cutoff P) (liftScore x P))/2^127 <= ev(Moment.rest (cutoff P) (liftScore x P))` (the window-level `hF`
  at the tape law; primed because `joinedOffset` already has the header-forecast `hF`), and
  `billL : ratio P*g.sumFee Load.directFee <= L/10^6`. `regular` is UNCHANGED. Inside `fromDrawsOffset` a new step `billB`
  (`ev bill <= r*L/10^6`) is proved as `reg` is, without `z`/`hz`: `bill_scale`, `mix.ordinary`, `g.rescale ... directFee`, `hr`.
  The last step calls `windowOffset` (with `billB`) instead of `window`.
* CONCLUSION CHANGED: `t.tape.ev t.tape.mx <= Alt131.c + availableOff P dOff f L cap heavy lin w r/2^127`, the window-level fact,
  NOT `loaded q p <= q*(1/2^127)`. `CellChoice.PrefixP.funded2754` (Uniform2752FinalPFunded.lean) consumes `available`, not
  `availableOff`, and no funding check exists for `availableOff`. A later module must supply `funded2754` for `availableOff`
  (a `ValidAt`-style nine-row check on `availableOff`, then the step from the window fact to `loaded q p`).
* `hv : Funded.ValidAt` is dropped (it belongs to that later module). `low`, `edge`, `he`, `p`, `pay` are kept as in `fromDraws`
  but are now unused (they fed `funded2754`); the later module can reuse them.

Constants that became functions of `P`: as in `fromDraws`. Literals unchanged: `380688`, `2^40`, `2^127`, `10^6`, `2/10^16`,
`512`, `Alt131.c`, the nine rows; `cap heavy lin` stay parameters.

Named hypotheses and 5713 status (neither is acceptance-interval item 1 or 15): (a) `total`, `hd` and the `ν`-law data are as in
`fromDraws`; `1 <= r` comes from `windowRows`; (b) data supplied by the consumer: `dOff`, `f`, `L`, `hdPos`, `hf0`, `billL`
(`billL` follows from the table bill of `reprice`-type facts), plus `mean`, `regular`, `high`, `R`, `R0` as before; (c) open
scan-range facts that no existing lemma proves at K = 5713: `hdb` and `hF'` (per-window measure inequality) and the `hF`
header forecast of `joinedOffset`.

Joint satisfiability: `dOff = cutoff P`, `f = 1` (so `hF'` is `0 <= ev(Moment.rest ..)`) and `L := 10^6*(ratio P*g.sumFee directFee)`
satisfy the new hypotheses, and the old ones are those of `fromDraws`/`joined`, so they are jointly satisfiable. -/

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

theorem fromDrawsOffset (P : _root_.Alias29.U2754.DigestP.Point) (cap heavy lin dOff f L : ℚ)
    {q : ℕ} (t : Trial I q) {w : Row} {r : ℚ} (h : (w,r) ∈ AllRows.rows)
    (low : 380688 ≤ q) (edge : w.lo ≤ q ∨ w = tightG)
    (x : Place → I → ℚ) {a d : ℚ} (total : a+d ≤ cap) (hd : d ≤ heavy)
    (hdPos : 0 < dOff) (hdb : dOff ≤ cutoff P) (hf0 : 0 ≤ f)
    (hF' : (1-f)*(t.tape.ev (bill (cutoff P) (liftScore x P)))/2^127 ≤ t.tape.ev (Moment.rest (cutoff P) (liftScore x P)))
    (nn : ∀ j i, 0 ≤ x j i) (ν : Law K) (m : K → Mask (Fin 512))
    (g : Load.Grid B) (localLaw : Load.TableLaw g)
    (carry : K → _root_.Alias29.U2754.DigestP.Carry P)
    (ordinary : replay P localLaw w ν m t.tape.toLaw x carry)
    (mean : ratio P*g.sumFee Load.linearFee ≤ lin/10^6)
    (other : I → ℚ) (z reserve : ℚ) (hz : z ≤ r*reserve)
    (point : ∀ i, t.tape.mx i ≤ max Alt131.c ((∑ j, liftScore x P j i)/2^127) + z/2^127 + other i)
    (regular : ratio P*g.sumFee Load.directFee + reserve ≤ a/10^6)
    (billL : ratio P*g.sumFee Load.directFee ≤ L/10^6)
    (c : Load.Charges) (high : ratio P*(c.pooledCost + 2/10^16) ≤ d/10^6)
    (big : Load.HighLaw c) (y : Place → I → ℚ)
    (large : ∀ j, t.tape.toLaw.ev (y j) ≤ ν.ev fun k =>
      batch (conditionalDraw P (m k) (carry k)) (big.readAt m k j)
        (2^40+w.cap) (fun _ => 0) default)
    (excess : t.tape.ev other ≤ t.tape.ev (sumAt (liftScore y P))/2^127 + Cap.F w)
    (he : t.tape.ev (terminalCost t.count.n w t.earlyScore) ≤ q*PrefixMean.fee w)
    (p : ℚ) (pay : p ≤ t.tape.cost q + t.tape.ev (terminalCost t.count.n w t.earlyScore)) :
    t.tape.ev t.tape.mx ≤ Alt131.c + availableOff P dOff f L cap heavy lin w r/2^127 := by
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
  have billB : t.tape.ev (bill (cutoff P) (liftScore x P)) ≤ r*L/10^6 := by
    rw [bill_scale,mul_div_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left (mix.ordinary.trans
      (g.rescale w r h Load.directFee Load.directNN)) (ratio_pos P).le) ?_
    rw [mul_left_comm (ratio P)]
    exact mul_le_mul_of_nonneg_left billL hr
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
  exact windowOffset P cap heavy lin dOff f L t.tape.toLaw (liftScore x P) h1 total hd hdPos hdb hf0 hF'
    (fun j i => mul_nonneg (ratio_pos P).le (nn j i)) first (joint_scale _ _ P joint) t.tape.mx other z
    point reg billB heavyB

theorem joinedOffset (P : _root_.Alias29.U2754.DigestP.Point) (cap heavy lin dOff f L R : ℚ)
    (R0 : 0 ≤ R)
    {q : ℕ} (t : Trial I q) {w : Row} {r : ℚ} (h : (w,r) ∈ AllRows.rows)
    (low : 380688 ≤ q) (edge : w.lo ≤ q ∨ w = tightG)
    (x : Place → I → ℚ) {a d : ℚ} (total : a+d ≤ cap) (hd : d ≤ heavy)
    (hdPos : 0 < dOff) (hdb : dOff ≤ cutoff P) (hf0 : 0 ≤ f)
    (hF' : (1-f)*(t.tape.ev (bill (cutoff P) (liftScore x P)))/2^127 ≤ t.tape.ev (Moment.rest (cutoff P) (liftScore x P)))
    (nn : ∀ j i, 0 ≤ x j i) (ν : Law K) (m : K → Mask (Fin 512))
    (g : Load.Grid B) (localLaw : Load.TableLaw g)
    (carry : K → _root_.Alias29.U2754.DigestP.Carry P)
    (ordinary : replay P localLaw w ν m t.tape.toLaw x carry)
    (mean : ratio P*g.sumFee Load.linearFee ≤ lin/10^6)
    (regular : ratio P*g.sumFee Load.directFee + R ≤ a/10^6)
    (billL : ratio P*g.sumFee Load.directFee ≤ L/10^6)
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
    t.tape.ev t.tape.mx ≤ Alt131.c + availableOff P dOff f L cap heavy lin w r/2^127 := by
  have hw : w ∈ tightTable := by
    change w ∈ AllRows.rows.map Prod.fst
    exact List.mem_map.mpr ⟨(w,r),h,rfl⟩
  let other := fun i => (sumAt (liftScore y P) i + sumAt e i - R)/2^127
  refine fromDrawsOffset P cap heavy lin dOff f L t h low edge x total hd hdPos hdb hf0 hF' nn ν m g localLaw carry ordinary mean other
    R R (le_mul_of_one_le_left R0 (windowRows w r h).1)
    ?_ regular billL c high big y large ?_ he p pay
  · intro i
    refine (point i).trans_eq ?_
    unfold other sumAt
    ring
  have b : t.tape.ev (sumAt e) ≤ R := hF e hdr
  unfold other
  rw [RootGame.div,RootGame.sub,RootGame.add,RootGame.const]
  linarith only [b,External.fire_nonneg w hw]

#print axioms fromDrawsOffset
#print axioms joinedOffset
end
end Short2755.Primary.RootGame.Alias29.Draw2754P
