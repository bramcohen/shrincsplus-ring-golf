# Direct source charge on the grid without a launch term

Use the namespace, variables and opens of
[ReaderSource](../../src/Uniform2752ReaderSource.lean) before
source_counts, importing also
[ReaderBill](../../src/Uniform2752ReaderBill.lean) with its opens.
The target here is the source premise of gridBounds_of_place_pop.
It does not contain the four launch fees of charge_bill.

## Statements

```lean
theorem ServiceTag.suffix_bill {q : ℕ} (s : ServiceTag q)
    (g : Game Answer) (u : ReaderAtom q) :
    castQ (s.rateSum g u + ind (s.marked g u)) ≤ s.bill g u

variable (tag : PairGrid Ω → Option T.B) (obs : PairGrid Ω → ReaderAtom (Q-2))
    (service : T.B → ServiceTag (Q-2))

def sourceFee : PairValues Ω := fun ω a r =>
  let i : PairGrid Ω := (ω,a,r)
  match tag i with
  | none => 0
  | some b => (service b).rateSum (gameAt F T Q z hu b) (obs i)

def sourceMark (ω : Ω) (a r : Fin (2^128)) : Prop :=
  let i : PairGrid Ω := (ω,a,r)
  match tag i with
  | none => False
  | some b => (service b).marked (gameAt F T Q z hu b) (obs i)

theorem suffix_source
    (ready : ∀ b, (z (some b)).service = some (service b) ∧ (service b).Calm)
    (count : ∀ b y,
      castQ ((((univ.filter fun i => tag i = some b).filter fun i => obs i = y).card : ℚ) /
        ((Fintype.card Ω : ℚ) * (2^128 * 2^128))) ≤
      castQ (T.w b) * Pr[= y | atomLaw (Q-2) (gameAt F T Q z hu b) (optionsAt F T Q z b)]) :
    castQ (gridMean (fun ω a r =>
      sourceFee F T Q z hu tag obs service ω a r +
      ind (sourceMark F T Q z hu tag obs service ω a r))) ≤
      ∑ b, castQ (T.w b) * restAt F T Q z hu b
```

## Proof

For suffix_bill commute the two rational summands. Apply castQ_subadd
to the indicator and rateSum. Expand bill and terminalPay. The first
term is exactly the indicator cast, by cases on marked, expanding ind,
castQ, marked, terminalCore and cleanCore. In particular signal tests
the original terminal core. Only the suffix test sees otherBad cleared.
The second term is bounded by suffixFee using cast_sum_le on univ
with summand

    fun j : Fin (q-4) =>
      (s.tick u.2.2 (s.cleanCore g u) (Suffix.idx j)).rate.fee.

This uses the cast inequality in the direction needed by the target.
It requires no cancellation in the extended nonnegative reals. The
sum includes the final tick even if its mark is true. At q ≤ 4 the
sum is empty, while signal may still hold.

For suffix_source apply source_counts to the given tag, obs and
displayed payment function. At tag none the two summands are zero
and ind False, hence the sum is zero. At b supply service b and both
projections of ready b. For any i in this fibre, split the product
index into its three components and rewrite tag i = some b in both
definitions. The goal is exactly suffix_bill at the game and
observation of that fibre. Use count unchanged. Neither the charge
nor the atom count is restricted by the success of a physical path.

## Shared parameters

For a logged panel family as in [TagPanels](TagPanels2752.md) take
the actual tag of (leaf b).physical with machinePrograms SignerLog.sub,
the given adversary and Q−2. The service equality is reflexive and
PhysicalTag.calm proves the other conjunct. Alternatively eliminate
logPanelService by classical choice once per b. Transport to different
idle defaults by the existing grid_change_idle argument. Use the
same sourceFee and sourceMark for the path and payment consumers.
In particular suffix_source does not prove that an arbitrary path
budget fits rateSum or that its event implies marked. The active
service comparison, the count at the installed observations and the
physical budget estimates remain separate premises.
