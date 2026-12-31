# Closing the three inputs at the fixed submission

Use the namespace and opens of SecurityBands2752. The goal is to
assemble the final theorem once the separate suppliers have been
closed. The reader may depend on the adversary and the budget.
There is no need for a universal choice of domain, tag space or
default tag.

~~~lean
theorem security_of_inhabited_readers
    (readers : ∀ (a : ShrincsGolf.Adversary images2752.sizes) (Q : ℕ),
      380724 ≤ Q → Q - 2 ≤ 2^127 → Nonempty (Reader2752 a Q))
    (low : 10^6 * (5713/4002 : ℚ) * tableCost repairRate ≤ 10375)
    (high : 10^6 * largeBill coreHeavy ≤ 71358/100) :
    images2752.Security
~~~

Apply images2752_security_of_bills with the last two arguments
unchanged. At a, Q, lo and hi the required term is Classical.choice
of readers a Q lo hi. Reader2752 is a structure containing data,
including a type K. A propositional existential cannot in general
be eliminated directly into that structure.

To prove readers, introduce a Q lo hi first. Eliminate the
existential physical inputs in the proposition Nonempty. Keep
one shared tuple for all the dependent arguments listed in
1.1.1. In particular the record rows must be over the same D
as the domain proof and the bound must hold for every default
tag of the same T. Use the Nonempty constructor on

    physicalReader a Q D Ut Us Ub Uo lo hi domain κ fact
      ft fs fb fo rows T rep hu full panels bounds transfer

with ReaderCharge open. This works also with an existential
choice of population type. Its Fintype and Nonempty instances
must be brought into scope before the application. The choice
of the default tag is internal to physicalReader. The bound
cannot be proved only for a different, externally sampled tag.

## Image and final declaration

At `19424381b`, Images2752 uses Keygen.Image2752.image,
SignerLog.image and Verifier.image in that order. SignLogImage2752
defines SignerLog.sub by the same submission constructor and
provides sub_eq by reflexivity. Hence CappedWriter.programs in
ReaderWriterLaunch2752 is definitionally machinePrograms images2752.
Both the result sizes and the programs agree, including the sign
program. Do not infer such agreement for legacy images merely from
equal signature lengths.

At `9b5586cc3` the only source occurrence of the name
images2752_security is the four-argument theorem in SecurityClose2752.
Rename that declaration before adding the final declaration, or
exclude that module if no other declaration needs it. Use the
three supplied closed proofs above, with the keygen argument
already discharged in SecurityBands2752. The target declaration is

~~~lean
theorem Alias29.U2752.images2752_security :
    Alias29.U2752.images2752.Security
~~~

Inspect this type and its axioms on the integrated build. The
conditional assembly does not certify any individual supplier,
the integrated import graph or a resource gate.
