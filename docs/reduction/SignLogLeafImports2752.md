# Lower leaf imports for triple agreement

The argument in SignLogTripleAgree2752 uses two inputs. The first
is the log builder with its fixed memory frame and group cuts. The
second is batch agreement. Importing both used to bring two different
declarations of LowerCall.Loaded into one environment.

Keep the lower builder proof through LowerLeaf.All.prices in
LowerLeafAllCore. Its statement depends only on the leaf groups,
ranges and installed trace. Neither the proof nor the group cuts use
the subsequent caller interface. LowerLeafBridge imports the core and
keeps its original caller declarations. SignLogLeafBuild2752 imports
only the core in place of that bridge. Thus the join supplies the only
LowerCall.Loaded on the triple agreement path.

This moves existing proofs verbatim. It adds no induction, computation
or arithmetic. Check the two import paths separately, comparing the
concatenated source with the previous declarations. Check the three
agreement theorems together with the group cuts on the join path.
