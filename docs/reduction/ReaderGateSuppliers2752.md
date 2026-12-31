# Physical suppliers of the population gate

Scope is main 339386afd1 and the application in
ReaderJointAssembly2752 §§1–3,5 at 93e7061c0.
Section 4.7 of ReaderStepCensus2752 tracks the physical instance.
All its rows remain open for Lean supply. A proof about an
arbitrary grid does not instantiate a single physical field.

## 1. Select one interface

ReaderPopulationGates2752 lines 38 and 129 quantify over G with
values ReaderGateOff and ReaderGateP respectively. Use the latter
for the placed route. The former would additionally require T₀,
Inst and the off-table conditions of ReaderGateOff2752 lines
179–210. Its hI about Inst is different from the launch bound.

There is also a declaration-name collision to resolve if retaining
both population variants. ReaderGridPPop2752 line 38 and
ReaderPopulationGates2752 line 129 both declare
`Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.installedPath2752_place_pop`
on this snapshot. They have different hypotheses. The first uses
hε and per-exterior hKb, the second uses aggregate hK. Identify
the target by file and signature. Keep one declaration of that
name in a common environment or qualify a renamed variant and
adjust callers. This is a source observation, with no claim
about which units are built together.

## 2. Construct the data before taking projections

Use the actual usable member, before summing its free completions.
ReaderPhysicalPlaces2752 §§3–5 gives the intended choices.
Construct Q and zavail on row-one degree-seven pairs, including
inactive blocks, keeping the closure before the current answer.
Construct M and hid using the selected index and projected grant.
Use the same examined requests for membership, fixed labels,
selection and uniqueness. R excludes both decoder domains.
U uses the classified chains and disjoint upper nonchain blocks.
Take the common background and then construct Δ.other and Δ.bg.
This order avoids solving a recursive specification. Supply the
site, shape, menu and live proofs at these choices.

ReaderGateDisj2752 lines 237–273 packs these choices. For given
D and Tf the equations below hold by reduction in its grid context.

```lean
theorem gate_inputs
    (D : GridData sz K V Ω)
    (Tf : Ω → Fin (2^128) → Fin (2^128) → Query → BitVec 256)
    (ω : Ω) (a s : Fin (2^128)) :
    (D.gate Tf ω a s).Δ = D.Δ ω ∧
    (D.gate Tf ω a s).sk = key a s ∧
    (D.gate Tf ω a s).Q = D.Q ω ∧
    (D.gate Tf ω a s).zavail = D.zavail ω ∧
    (D.gate Tf ω a s).M = D.M ω ∧
    (D.gate Tf ω a s).hid = D.hid ω ∧
    (D.gate Tf ω a s).U = D.U ω ∧
    (D.gate Tf ω a s).R = D.R ω ∧
    (D.gate Tf ω a s).bg = D.bg ω := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
```

The table needs its own row. In ReaderPlace2752 lines 59–72
placeT overwrites prescribed entries and supplies background
outside the gates except on Gen. At a background query with
these guards, setting Tf q to 1 and bg q to 0 gives placeT q
equal to 0. Hence no general identity with Tf follows from the
two grid projections. Supply the actual placement fixed point.
Then fullGate in SignLogInstalledGridCarrier2752 at 9b170ece2
changes only T and its placement proof, preserving the displayed
fields. Instantiate the expanded grid using the same inverse
link and decoded spare as ReaderJointAssembly2752 §5.

## 3. One law and one grid

CM, PM and FF below mean the three formulas in
ReaderGridTransfer2752 §6. CM requires both equal exterior mass
across columns and a common mask. PM includes unusable leaves
and uses the physical table at fixed column and coin prefix.
FF sums over a class fixing the free set and schedule as a
function, preserving the free vector and suffix joint law.
Conditioning on a fixed suffix instead would fail already for a
single fair bit, since the opposite bit then has mass zero.
The proofs must all use the same law and decoded table.
ReaderMeasureProof2752 §§2–5 describes three transcription
targets. None of the three proposed filenames in §6 exists at
this snapshot. Track the obligations even if they land split
across different files.

## 4. Instantiate the nine bounds

Use the exact binders in ReaderPopulationGates2752 lines 172–194
for the placed instance, or lines 81–103 with the off grid.
The charge M and budget T there are rational arrays, distinct
from the decoder and table fields. Use ReaderLiveCounts2752 §1
at 307807da3 for the counts on the selected grid. On usable
rows an existential indicator is bounded by the corresponding
sum by retaining its witness, with all other terms nonnegative.
Set counts to zero elsewhere. For eD, eM and eA sum the
pre-answer atom bounds for those same counts and live kinds,
with readerGamma only on Z. The class transports and eligibility
hypotheses of 4.4 remain necessary.

For hI use the installed launch estimate in §5.3 with the
auxiliary Kc of 5.1.2.10. For hK sum the hKb inequality in
ReaderGridPPop2752 lines 97–99 over ω. The constant slack then
has multiplier (2^128)² times the number of unusable exteriors.
Substitute hε to obtain exactly the aggregate term
3115008 · 2^40 · ε · (card Ω₀ · (2^128 · 2^128)).
Use the same M and star throughout. For hL specialize §5.9 to
the same pre-exchange population including the off-mask zeros.
These are applications of earlier obligations. No second fee
or checking allowance is booked by the references.
