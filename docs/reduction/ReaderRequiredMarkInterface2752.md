# R.12.5 transport of the least required mark event

[ReaderForcedMarks2752](https://github.com/bramcohen/shrincsplus-ring-golf/blob/2fb372f5830c966223d568898a1edbbd95c3d2a2/docs/reduction/ReaderForcedMarks2752.md)
fixes the installed source, the projection and `L_ev`. The Lean proof can
eliminate the existential event before trying to exhibit actual marks.

## Change the alarm target on an existing witness

In namespace `Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease`,
reuse the ambient binders of `ReaderVerifierRelease2752` for this definition.

```lean
def Installed.mapAlarm {E' : Prop} {g : Game _root_.Alias29.Digest.Answer}
    {r : Starts} {T : DigTab}
    (u : Installed pg sk h m d es need P xs y E g r T) (f : E → E') :
    Installed pg sk h m d es need P xs y E' g r T :=
  ⟨u.list_eq, u.answer_eq, u.present, u.covered, f ∘ u.alarm, u.rows, u.writer⟩
```

The `writer` type depends on `rows`, which is carried over as the
same field. Lifting `mapAlarm` under the existentials and `Nonempty`
leaves the machine, decode, history and game witnesses fixed.

## Exact event interface

For the following propositions let `I` be the full grid, `Live : I → Prop`,
`Pre : (i : I) → Live i → Prop`, and
`W : (i : I) → Live i → Prop → Prop`. The final argument to `W` is the
alarm target. Let `B` be the tag type, `O` the observation type, and `J`
the initial slot type. Define

```lean
def Required (i : I) : Prop :=
  ∃ u : Live i, Pre i u ∧ ¬ W i u False

def requiredObs (tag : I → Option B) (obs : I → O) (b : B) (o : O) : Prop :=
  ∃ i, Required Live Pre W i ∧ tag i = some b ∧ obs i = o
```

With `tag : I → Option B`, `obs : I → O` and
`mark : J → B → O → Prop`, the interface is

```lean
theorem exists_alarm_event_iff
    (mapW : ∀ i (u : Live i) {E E' : Prop}, (E → E') → W i u E → W i u E')
    (tagLive : ∀ i, tag i = none → ¬ Live i) :
    (∃ η : I → Prop,
      (∀ i (u : Live i), Pre i u → ¬ η i → W i u (η i)) ∧
      (∀ i, tag i = none → ¬ η i) ∧
      (∀ s b i, tag i = some b → η i → mark s b (obs i))) ↔
    ∀ s b o, requiredObs Live Pre W tag obs b o → mark s b o
```

For the forward direction, take a forcing copy from `requiredObs`.
With `¬ η i`, the machine clause supplies `W i u (η i)` and `mapW`
takes it to `W i u False`. This contradicts its required witness.
So `η i` holds and the mark clause applies at the supplied slot `s`.

For the reverse direction choose `η = Required Live Pre W`. From
`Pre i u` and `¬ η i`, classical contradiction gives `W i u False`.
Apply `mapW` with `False.elim`. If the tag is absent, `tagLive`
excludes every witness to `Required`. With tag `some b`, the
copy and `obs i` give the witness used by the projected mark premise.

For `ConcreteDirectSpec` use `PairGrid (S.P.space (Q - 6))` for
`I` and `S.B.usable i.1` for `Live i`. Use the five hypotheses
ending at `¬ (w.I ∨ L_ev i.1 i.2.1 i.2.2)` for `Pre`, and the
full witness conclusion of `h_machine` for `W`, with the target
argument of `Installed` abstracted. The fourth premise keeps the
inclusive bound `i ≤ Q - 6`. Use `h_usable_tag` for `tagLive` and
the existing `gridTag`, `gridObs`, and `s.marked g` in
`h_suffix_hit` for `tag`, `obs` and `mark`. The mark test must
hold for every initial slot even if only one half-pair forces its
observation. Actual coverage of those observations is a producer
obligation.

## Specialize the slot quantifier for the concrete reader

The actual active slot game is independent of the initial slot in
`Uniform2752ReaderPhysical`. Here `P` is the physical panel family.
Use the ambient binders of `ReaderCharge.gameAt` and the
`slots` for `images2752`.

```lean
theorem gameAt_slots_base_eq (b₀ b₁ b : T.B) :
    gameAt F T Q (slots T a Q P b₀) hu b =
      gameAt F T Q (slots T a Q P b₁) hu b := rfl
```

In the definition of `gameAt` the inspected slot is `some b`
for both terms. The `some` branch of `slots` returns `(P b).slot`
and does not use the initial slot. The `none` branch can still
depend on that slot.

In `ConcreteDirectSpec.h_suffix_hit` the service tag depends on
`b` and the observation depends on the grid index. Only the
`gameAt` expression mentions `b₀`. Thus the projected mark test
can use the initial slot `b` at each present tag `b`. For the
forward implication specialize the universal test at that slot.
For the reverse implication rewrite the game for an arbitrary
initial slot with `gameAt_slots_base_eq b₀ b b`. This proves the
original all-slot claim without a nonemptiness assumption on
the tag type. The same reduction applies to `h_suffix_fee`.
Actual signal or target coverage of each forcing observation
is still required.
