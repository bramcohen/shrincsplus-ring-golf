# Observed lower leaf reads

Strengthen the invariant of ReaderLinkTop2752 to the conjunction
of noKey and the exclusion of both leaf classes for every layer l
below 3, arbitrary tree t and leaf j. The PRF and layer-three
kind-zero headers produce prf or wotsChain. The reachable scan
packets satisfy topPacket, which excludes both lower leaf classes
by splitting l into 0, 1 and 2. The QAll induction is unchanged.
In particular this argument does not cover a layer-three leaf.

Given replay, a seen query q and its returned word v, suppose
the classifier is htLeafFirst or htLeafAgain at l < 3. If q is
internal, it cannot occur in the top scan by the invariant and
so appears in a signing trace. Otherwise seen_stage gives a
canonical key query or a first exterior read. Classification
separates the three key queries from either leaf kind. Hence
each seen lower leaf word lies in a signer trace or is a first
exterior read, including words seen by a repeat request.

Apply this twice to a verifier packet using leaf_input and
leaf_repeat. In the signer branch the exact remaining obligations
are the paid first-slot and value equality for the first read, and
a paid predecessor whose step gives the repeat for the second.
Together with leaf_transfer these imply the ordinary paid-or-ordered
alternative. This decomposition gives no release information for
signer queries by itself.
