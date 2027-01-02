# Layer six at a26965a5ae

The installed construction takes an OwnerInputs argument. There is no
canonical extraction of its read functions from a member in orderedData.
For the existential reader choose the following argument BEFORE forming
the ordered rows. All constants here are exact by definition.

    def pinned {M : Type} (f : OwnerInputs M) : OwnerInputs M :=
      { f with
        one := fun _ _ _ => (0 : BitVec 256)
        two := fun _ _ _ _ _ => (0 : BitVec 256) }

    let f₀ := pinned f
    let f₁ := offerInputs input f₀

Then for every pair v,t of the member type, both

    f₁.one v = f₁.one t
    f₁.two v = f₁.two t

are rfl. OwnerInputs.withCarry updates start and offerInputs additionally
updates higher. Neither rewrites a read field. This proof uses no
decoder equality, mask equality or equality of the members. More
generally both functions may be specialized to the same raw ticket
via congrArg if needed.

## Placement

Use orderedData d f₁ as the base for winnerSpec with f₀. Updating the
ordered fields twice gives the same data because orderedTable and
ordinaryVector read the unchanged row and the same owner inputs.
Keep this choice for the issue and rank theorems, which parameterize
over f. In winnerCacheOffMask supply both equalities by reflexivity
after specializing f. In pointAt the last two fields reduce to the
same functions. PointOwner.offers on a fixed X already preserves
them. Hence offersOffMask is applicable to the same X at both hashes
once seed, old Fits, attachment, packet and off-mask agreement are
available. No replacement of cache words after choosing a back pool
is justified by this construction.

The zeroes are cache candidate payloads. Ordered.cache still constructs
its unary indices and linkedPair list from lookup and presence.
The membership arguments in NonceCandidateVisits use the corresponding
read as a witness. They do not compare that witness with a physical
oracle reply. For actual matching painted replies use the matched-word
comparison in PR 577. This choice proves equality of the two function
fields, not an equation saying an arbitrary hash returns zero.

## Scope of the result

A universal claim for an already fixed f is false. For different
members t and v let each function ignore its slots and labels and
return 1 at t and 0 elsewhere by classical equality. Both equalities
then fail by evaluation. The same issue occurs for a function reading
an overlaid free word as in PR 569. At the record level choose f₀
at construction time. If a later consumer requires a specified
nonconstant reply law, provide its protected-data factorization
separately. No such law is implied by offerInputs itself.
