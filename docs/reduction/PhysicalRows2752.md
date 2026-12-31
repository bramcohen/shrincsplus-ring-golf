# Coupling the four reader decisions to a fixed exposed record

In Uniform2752.ExposedRows on f2a8c055ff. Keep the physical preparation,
its key projection and its actual exposure map fixed by the comparison
experiment. Do not quantify existentially over the exposure map.
The following is the support criterion needed after InstalledRowsTest2752.

```lean
theorem physical_rows_iff {Raw Ans At As Ab Ao Z B : Type}
    (D : Finset Query)
    (law : ProbComp (Raw × (SecretKey × (D → Ans))))
    (T : Raw → SecretKey → At → (D → Ans) → Prop)
    (S : Raw → SecretKey → As → (D → Ans) → Prop)
    (F : Raw → SecretKey → Ab → (D → Ans) → Prop)
    (O : Raw → SecretKey → Ao → (D → Ans) → Prop)
    (prep : ProbComp Z) (key : Z → Raw × (SecretKey × (D → Ans))) (view : Z → B)
    (hm : evalSPMF (key <$> prep) = evalSPMF law) :
    let rows := decisionRows D law T S F O
    (∀ z ∈ support prep, ∀ w ∈ support prep, view z = view w →
      rows.record (key z) = rows.record (key w)) ↔
    ∃ decode : B → rows.B₀,
      (∀ z ∈ support prep, decode (view z) = rows.record (key z)) ∧
      evalSPMF ((fun z => (key z, decode (view z))) <$> prep) =
        evalSPMF rows.joint
```

For every occupied fibre select one supported representative, taking
its four evaluated decisions. On empty fibres return four constantly
false predicates. The hypothesis identifies each supported decision
tuple with that of its representative. Apply the contributor's
evalSPMF_joint_eq_of_exposed_prep to that support equation and the
given key marginal. Conversely two supported points with equal views
have equal decoded tuples by substitution. The decoder receives no
answer table. A pair of supported points sharing the view and differing
on even one address refutes the left side by applying the corresponding
projection and evaluating at that address.

For Reader2752 let key z = (ρ,(sk,y)) be the draw on the enlarged
domain. Use the four W predicates with keyRec sk. The view is B of
UpperLaw §5.1, shared with the same comparison. Prove the left side by
product and function extensionality. For upper decisions use
upperDecision_of_exposedClass on the two completions of the same
exposed classification. A success cylinder needs disjointness from
zeros at that input, a failed singleton needs the entire block and
the corresponding zero test, and a disabled class needs neither.
Where the zero set depends on key records, equality of the exposed
test result on a singleton must itself be justified. Use the owner
normalization bit for the fourth projection. This criterion retains
the supported physical obligations and the marginal as inputs.
It does not derive them from the old fifteen fields.
