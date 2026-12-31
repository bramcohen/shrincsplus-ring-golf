# Singleton traces at the two public callbacks

Use NonceExitCalls2752 at a198c0b72, remaining segments. Keep
Chain.Listed from NonceMixedChain2752 at the common permission
layer. The additional statements in the existing namespaces
are the following refinements.

* In OwnerPass.enterGood and Ready.goodBody replace the path
  clause by Chain.Listed p h s u n [query s] with the existing
  endpoint and step variables. Do the same in Ready.listedTotal,
  projecting Ready.goodTotal for callers needing only good.
* In Sides.quiet retain Chain.Listed p q s t n []. In Sides.root
  retain Chain.Listed p q s t 50 [query s g l r].

For each actual ecall use Prefix.hash, TracePrefix.hash and
the permission already obtained from the offer or root position.
Rewrite the input by the existing instruction certificate. The
offer preparation is dry by drySteps. The post-hash portion of
the body, ordinary return and refused return are dry by the same
proofs already used in goodBody and goodTotal. In particular
status four still charges the singleton. At root the two uses
of quiet similarly supply the empty lists. Concatenate using
Listed.trans. The singleton remains the entire list in both
cases. The matching join already exposes its singleton in
matchWalk. Use publicOffer, publicRoot or publicJoin at the
respective singleton when strengthening the comparison.
