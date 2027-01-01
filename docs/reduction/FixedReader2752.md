# Exactly when one log reader admits a unit record

Use the rebound signer at 09fb8e3a4 and the namespace of
Uniform2752ReaderLogRecord. With the opens there, set

```lean
def UniformRows {a : Adversary images2752.sizes} {Q : ℕ} (r : LogReader a Q) : Prop :=
  ∀ ρ sk, r.Ut ρ sk = r.Ut referenceTable 0 ∧
    r.Us ρ sk = r.Us referenceTable 0 ∧
    r.Ub ρ sk = r.Ub referenceTable 0 ∧
    r.Uo ρ sk = r.Uo referenceTable 0

theorem unitRecord_iff {a : Adversary images2752.sizes} {Q : ℕ} (r : LogReader a Q) :
    Nonempty (RowFactors (D := r.Dm) (fun _ => ()) r.Ut r.Us r.Ub r.Uo) ↔ UniformRows r
```

Given a factorization on Unit, evaluate each of its four equations
both at (ρ,sk) and at (referenceTable,0). The right sides agree by
reduction, since both arguments to rep are (). Compose the first
equality with the reverse of the second. Conversely choose rep
constantly zero and apply function extensionality twice to each
projection. Thus the producer need only supply one concrete log
reader with these four pointwise equations. In particular constant
rows give four reflexivities. The forward proof does not require
the original representative to be zero.

Use FixedLog and fromFixedLog of [ShellSecurity](ShellSecurity2752.md).
In Alias29.U2752 with the opens of SecurityClose2752 use

```lean
theorem security_of_uniform_rows
    (supply : ∀ (a : ShrincsGolf.Adversary images2752.sizes) (Q : ℕ),
      380724 ≤ Q → Q - 2 ≤ 2^127 → ∃ r : LogReader a Q, UniformRows r)
    (hM1 : 10^6 * (5713/4002 : ℚ) * tableCost repairRate ≤ 10375)
    (hH1 : 10^6 * largeBill coreHeavy ≤ 71358/100)
    (hkg : ∀ h sk, 380724 ≤ _root_.Alias29.Contest.calls h
      (_root_.Alias29.Contest.machinePrograms images2752 .keygen sk)) :
    images2752.Security
```

Apply images2752_security with fromFixedLog SignerLog.sub_eq.symm.
For each admissible pair eliminate the existential into Nonempty,
use unitRecord_iff backwards on that very reader, and pair the
witnesses. Keep all three numeric premises. The equality is available
on the rebound tree. On the old tree the sign byte lengths 72816
and 72984 would contradict equality by applying byteSize at sign.
This is a conditional assembly step within the 4000-byte allowance
of section 1. It does not supply the reader or the physical costs.
