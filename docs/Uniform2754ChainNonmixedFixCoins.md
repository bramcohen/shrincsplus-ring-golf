# A common finite sample for the assembly

The reduction in [Assembly](Uniform2754ChainAssembly.md) can use a single seed-independent tape space and a single table domain. This matters when the reference reader must have the same behavior across several seed choices.

## Coins

For fixed programs and player put P(s) = FixedDraw.charged alg player s and take

    K = Finset.univ.sup (fun s : SecretKey => coinBound (P s)).

Every execution in the experiment uses a tape drawn from TS K. Take one representation of this law by represented before sampling the secret. For every fixed s and table h, apply [withCoins](../src/Alias29ColumnCoins.lean) at offset zero with the inequality from Finset.le_sup. Exactly the calculation of [FixedDraw.average](Uniform2754FinalCoins21.lean) then identifies withKey with the expected indicator using this one representation. Finite sums can be exchanged with the seed and table sums. The tape after the initial secret choice is independent of that choice. The original representation with size coinBound (P s) is valid pointwise, but its index cannot generally be frozen when changing s.

The bound includes all branches of the charged computation. No assumption about the distribution of reached branches enters this step. Use the same total tape function for the reference policy, including after a discrepancy. Only agreement through the first discrepancy is needed. If an additional independent reference computation requires fresh coins of its own, draw a separate padded tape by the same finite maximum argument. Neither bound affects the public clock or the cost in the actual program.

## Table domain and padding

[Bank.book](../src/Uniform2754ImagesDomain.lean) contains every one-block query at every seed. The domain in [runDomain](../src/Uniform2754FinalRun21.lean) adjoins the footprint of the whole game, which already incorporates the secret draw. Use the screened program in this definition. Equivalently take the finite union over every secret of the corresponding footprints together with book. If further templates are needed, close under their finite parameter ranges before sampling. Restricting an independent uniform table to the original domain preserves its law by the constant number of extensions. The restriction is enough for game evaluation by footprint agreement. Thus neither the domain nor the background function type communicates the seed.

For fixed raw packet draw r, keep the original mass of r, with a full independent background z on that domain. [install](../src/Uniform2754ImagesFill.lean) overwrites select(seed128 s) with scatter r. The coefficient positions vary, but r and z have fixed types and laws. Read_installed and untouched give the desired entries directly. In the packet reweighting of [replayInstallation](../src/Uniform2754FinalReplayPackets21.lean), the fiber of unpackCoefficients depends only on the packet value. Its size and the conditional averaging operation are independent of s. The uniform install_law concerns the original uniform raw draw only. After reweighting, use the installed mixture itself for the comparisons.

Use the separate backgrounds of [SecretFiber](Uniform2754ChainSecretFiber.md) for masked families. The stopped exposure proof can pad by unused locations to the fixed domain size, or draw a full indexed background and overwrite the genuine trace. The values of the fillers can be independent of s. The selected filler addresses and lengths can depend on s and stay private. Never identify the independently drawn background at a genuine address with the overwritten physical entry. For starts keep independent high bits at every message, and for digests keep a raw conditional draw for every frame and possible decoded result. Unreachable empty fibers get arbitrary defaults. The conditional decoder can depend on flags and marks. It uses no genuine address as its index. As in [Boundary](Uniform2754ChainBoundary.md), reaverage the components required by each comparison before fixing any further records.

## Conditional averages

For [Comparison](../src/Uniform2754FinalAveraged.lean) let C be the common finite product of exterior sample indices, including private indices needed to reconstruct the player, with starts and decoded digest draws left to the game. Conditional decoder tables can be represented in the full finite product of the raw answer types. On supported f use the conditional law of these indices given f. On zero-mass f use a point law, zero amount and zero gap. Take n identically zero. Choose the input and policy for each index before any horizon or row is selected. The policy may use only the permitted release, even though the index stores more data. Use a zero-reward stopped branch for missing pairs, or apply the grouped estimate to the present-pair submass and extend the invoice by nonnegativity of quote. The latter needs no claim about a default player's trace. The two actual marks suffice to fix the game, so [Group](Uniform2754ChainGroup.md) applies to the conditional law inside each supported fiber for each allowed pair of lists.

For the screened leaf test [guardedUnit](Uniform2754FinalGuarded21.lean) already implements the needed bound. Set accept true on original failure and on successful searches exactly when the consumed buffers pass. This choice makes the no-exception premise follow from the two duplicate exclusions on successful searches. The replacement flag is then exactly the screened failure. The stripe preservation step still requires the stopped-buffer equality in Assembly.

These changes introduce no extra payment. They are a paper correction to the conditioning argument and do not certify the machine implementation.
