# A5 selected visit with the retry bank

The inference from ScanAt to TopBank is too strong. In a valid scan
state change only the 32-bit field at LeafMark.high 0 to 2. This field
lies outside the scan header, bitmap, saved path, log, counts, tokens,
pads and data frame. Retained.read zero extends it, so the concatenated
record is at least 2·2^128, greater than 131·2^121. This witnesses the
missing premise for launch. It does not refute the unstrengthened
comparison conclusion. Use ScanB at the input of the visit.

For x : Paid and launch : Launch x d w put T = (program x.v).S x.r x.a.
The target at the launch state is

```lean
Reached x.h T x.p ∧ LogCap.ComparedVisit x.h w T x.p 2794000000 ∧
  ∀ f, T.outcome x.h x.p = .inl f → TopBank (runPrefix x.h w f).1
```

* Start lowerBodyBank at HT2 with target 0 and state w. For each true
  stage flag apply Pass.transfer to the Compare projection. Its first
  component gives the exact nextReady witness on the physical treeRun
  state with target the model returned. Thus every demanded call to
  lowerBodyBank and finally ownerBodyBank has its own incoming witness.
  The owner also uses startupBanksOfPaid. No call after a false flag is
  needed.
* Apply goodFinish to each reached isolated walk. For lower stages
  clean_tree removes the pure record and leaf wrapper. At the owner the
  final bind contributes an empty call list. This proves Reached.
* Use choice_pair with these same three readiness relations. Its bound
  is 721000000 + 698000567 + 674000346 + 700000359 + 45 =
  2793001317, within 2794000000. For a failed outcome, of_stages splits
  by the first false flag or the final none. At each lower exit take
  HasCounts and TopBank from that lowerBodyBank. For none take both
  from the miss implication of ownerBodyBank. In all four cases the
  state is definitionally the first projection of runPrefix.
* Given ScanB, selection and payment, package Paid and use
  physicalLaunchGoal with the input bank. Retain the decoded request,
  the steps as an ExitLink and the above failed bank. The total including
  the five extra steps is at most 5833 + 2794000000 + 5 = 2794005838,
  within 2839000000. This is SelectedPaths with ScanB as input and an
  extra bank at the failed prefix, available to the paid retry.
