# Separate the old Interior per-case endpoint

On the InteriorGrants stack at 9a874f9c2, leave every statement used
by grant_tickets unchanged. Remove the import of InteriorBandTicks
from InteriorBandSchedule. Retain the three imports InteriorBandRoute,
InteriorBandPlan and InteriorFoldTickDefs (all with Uniform2752 prefix).
These were direct or inherited dependencies of the old import. The
first brings the spill and helper results, the second fixes selected.

Keep all definitions and proofs of PathsAt through PathsAt.compare.
Keep the definitions of Kernel, Schedule, previous, kernelCost and Sound
and theorem sound_of_paths in InteriorBandAssembly. Nothing here
requires a numerical entry of bandsAt.

In a separate optional module importing both the new Assembly and the
old Ticks put the exact declarations at 9a874f9c2 in this order.

1. Schedule's joint_of_paths with its original variables and opens.
2. Assembly's Certified, Sound.hX and joint_of_kernel.

Their arguments, conclusions, proofs and axiom reports are unchanged.
Both closing theorems still yield the old 2530580843 tick ceiling.
They cannot establish the new target. In the new proof, use
PathsAt.average in paid_of_members, sum those fibres in grouped_pair
and apply grant_tickets as in InteriorShares2752. This pays the scaled
joint cap under exactly the member premise. No conversion of an
aggregate bound into separate case bounds is valid or needed.

Check that no surviving root has a second route to the Ticks files.
Other occurrences of Certified, including those concerning Fast, are
distinct declarations. An old client needing the numerical conclusions
must import the optional module. This implements the 576,341 B
conditional removal in FullRoute and confers no additional credit.
