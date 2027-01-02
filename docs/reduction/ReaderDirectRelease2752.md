# Paired release on the chosen direct draw

W21.130 follows ShellNonce2752 section 5.8 at 272f4b4f4 on the
DirectData base 09fb8e3a4. Use the same Q, d and fixed b as
directPopulation. Write B for installedDraw of the direct rows and
w for runTrial at (ω.val,i,j), with ω usable. Fix L and the marker η
on all triples. Fix the actual list xsA and submitted answer yA as
functions of usable triples before any event test.

At ω,i,j take the service gridServiceP B.layer B.suffix ω, tree
B.tree ω, labels B.labels ω, the bad input gridIEP of B.gate and
the full B.oracle ω i j. This last term reduces to gridDestP.
OnDraw.hash alone supplies only a restricted hash and does not
justify an equality of functions on the unrestricted domain.
Use programs, key i j, Q−6, B.keep, the service generation event,
failure w.I ∨ L and marker η at this triple. Require the supplied
list to be empty on failure. Under keep, no generation, no bad
input, agreement through Q−6, no failure and no marker require a
Machine and Installed for the same replay, history, full oracle,
point2752, list, answer and marker as in release_pair.

Apply VerifierRelease.release_pair once at these arguments. Project
the result at each triple to obtain both universal premises so and
signal of the population grid. The second projection handles failure
by event_nil and otherwise uses the same localRun as the first.
No event hypothesis is passed to the replay supplier. This is a
conditional interface. The physical replay and packet, alarm and
writer evidence in Installed remain inputs, as do the link and
marker functions and actual list and answer with the empty case.
