# Selected result audit

SelectedResidue2752 at 7819209661b4dd27e3965b81ff2a5d7a376666e6
on bramcohen/astra-w23-census passes on paper for both statements.
This review treats selectedResult as a premise. The Lean status
of that premise remains separate.

In SignLogReturnReports2752.Selected.finish the final Output
has the row of the *path* argument, initial state the state
at resultPC, and final state the evaluated run at the chosen
place. This direction matters because path_target in
SignLogSegments2752 evaluates readTarget at the final state but
Lower.label at the initial one. For cx these are exactly the
chosen run of selectedResult bx cx and the state t. For cy they
are the other chosen run and v. Thus after these four rewrites
the goal is equality of (true,A) and (true,B) iff A = B, with
A and B the asserted residues. Apply congrArg Prod.snd and
congrArg (Prod.mk true) respectively. Each selectedResult
uses one trace index twice. The two applications share no
trace index constraint.

For selectedWords reduce the let in SignLowerPath.label. Both
memory addresses use depth zero and the second offset is eight.
Congruence of value in the two premises suffices and the divisor
depends only on the common layer. SameCells.lo and hi supply
exactly these two equalities when specialized at a common place
and pairs. The argument removes link equality at this final
consumer only. It cannot infer any Chosen or Selected evidence
from a residue or from a successful result alone.
