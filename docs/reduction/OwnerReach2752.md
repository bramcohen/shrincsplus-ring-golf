# Which signer imports can actually disappear?

**Boot replacement alone can remove at most 591540 B of the
6560036 B boot closure** if every other source keeps its imports
outside the replaced module. Even an empty replacement for boot,
floor, local witness, S11Complete and OwnerPhysical together leaves
6435439 B on the owner route. The upper proof must also change,
or other sources must shrink. This is a conditional ceiling on
source removal by import changes alone. No proposed empty
replacement would suffice as a proof.

## Reach invariant

Represent a module by a vertex. Walk from a synthetic source
pointing to the four roots. For a cut C use the same edges
except that one cannot enter C. The synthetic source is fresh.
The precise statement for a possible Lean audit is

    theorem survives {V : Type} (E : V → V → Prop) (C : V → Prop)
        (s v : V) (hs : ¬ C s) :
        Relation.ReflTransGen (fun x y => E x y ∧ ¬ C y) s v ↔
          ∃ p : List V, (s :: p).IsChain E ∧
            (s :: p).getLast? = some v ∧ (∀ x ∈ s :: p, ¬ C x)

The reflexive path has empty tail and uses hs.
Append the endpoint for each final step and use its nonmembership.
Conversely induct by removing the last element of the tail,
whose incoming edge is given by the chain. The nonempty prefix
starts at s, so has a last element even for a single step.

Consequently a reachable module disappears exactly when **every**
original path to it meets C. The work list computes the least
closed set by marking each vertex once and queuing all its allowed
children. Every mark has a witness by extension. Upon exhaustion
an induction on witness length proves every reachable vertex marked.
Subtract the resulting set from the original once, even for
intersecting cuts. Removing the nodes themselves gives an upper
bound since real replacements can have positive cost and imports.

## Four-root check

At SignerBoundary2752 revision 90c049b9e capture the full stdout
from SignerClosure2752.py with --cuts --boundary S --manifest.
Pass the output file to
`python3 -I -B docs/reduction/scripts/OwnerReach2752.py manifest BLOBS` with
one raw file per owner or four entry in BLOBS, named by its Git blob ID. The script checks the manifest
digest, reads the headers, reapplies the three redirects and
restricts edges to the four-root union. O, B, F and L denote
SignLogOwnerComplete2752, SignLogBootComplete2752,
SignCallFloor2752 and SignLogCapLocalWitness2752 respectively.

| Exactly these roots reach a module | Modules | B |
|---|---:|---:|
| L | 5 | 14587 |
| O | 1039 | 5003097 |
| OB | 121 | 753621 |
| OBF | 619 | 3819423 |
| OBFL | 291 | 1986992 |
| OL | 2 | 5798 |

Include J for SignLogS11Complete2752 and P for SignLogOwnerPhysical2752.
A cut also blocks imports of the module through other roots.

| Cut | Removed modules at most | Removed B at most |
|---|---:|---:|
| B | 87 | 591540 |
| F | 9 | 48550 |
| J | 179 | 1349542 |
| P | 334 | 1266969 |
| BJ | 267 | 1947809 |
| BJP | 1016 | 4988763 |
| BFJP | 1042 | 5104457 |
| BFJPL | 1055 | 5148079 |

The last cut leaves 4441722 B over at GateVerdict2752 revision
02b9886df. Of the remaining 6435439 B, S11Owner alone still
reaches 6431352 B through UpperAssembly and OwnerReferenceCarry
reaches 6419006 B via UpperRecorded and UpperStartup. Their
intersection is at least 6414919 B by inclusion and exclusion.
A solution targeting only one caller cannot recover that overlap.
Look for a joint proof of the upper statements with shared evidence.
No byte, time or security credit is taken here.
