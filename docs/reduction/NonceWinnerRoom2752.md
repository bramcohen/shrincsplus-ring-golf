# One fallback for paid winner rows (R.13.7, R.14.2)

Fix any direct rows rs (in fact any SignedRow family), MemberTab, Q, sites,
G = plan (compiled rs Q) sites, n = Q-6, B = installedDraw rs Q sites b.
All equivalences below are separately for each pair i,j of halves.

1. For any finite nonempty E and u : PoolReadout B a sites E,
   there is a Physical B a installationSeed sites i j, on this very b.
   Take ρ from B.free i j (G.fibres n b i j). Then
   B.before (ρ w) i j = B.lastTable w i j and coins (ρ w) = coins w.
   Put e = ρ.symm.trans (u.pool i j). Evaluating both identities at
   ρ.symm w and composing with u.last and u.coins gives exactly the
   table and coin laws of physicalOfPool for e. No choice of fallback
   or new column law enters.

2. Room rs Q sites ↔ ∃ b, Nonempty (PoolReadout B a sites (Replicas rs Q sites)).
   Forward is poolReadout. Conversely choose such b,u. Write X for
   LocalPool (Rows T a D R) D n and S = G.spare. The identity pool index
   g = G.poolIndex n (Equiv.refl X) is the reordering of G.flatten n
   into the canonical pool. Its source and private tape at g w are
   definitionally originalAt and coinAt of row (G.flatten n w).1.1.
   The permutation of X × S
       flatten.symm ; ρ.symm ; u.pool i j ; g.symm ; flatten
   therefore sends each (x,s) with x active to some (x',s') with
   (coinAt x'.1, originalAt x'.1 i j) = (coinAt x.1, G.placed i j x).
   Indeed apply step 1's two identities at flatten.symm (x,s), then
   G.before_eq and the active branch of Draw.before.
   Restrict to the active fibre at a fixed pair y, retaining the spare
   coordinate. This injects the demand fibre times S into the supply
   fibre times S. Cancel card S > 0 by G.hasSpare. This is Room.
   No positivity of tickets is needed for this direction. The exact
   replica type is used to identify g. Arbitrary E need not be this type.

3. For W = winnerOrdered input d f hb Q take rs = directRows W hb.
   Given Room, Nonempty R and T.Represents keys, choose b,u by step 2.
   Replicas is inhabited by tickets_pos using leaves_one, Nonempty R
   and hasSpare. Step 1 gives simultaneous Physical. Message inclusion
   supplies winnerAgreement and winnerRankEvidence on that very u.
   PriorRelease W hb Q sites b inside u implies AtDraw rs Q sites b inside
   by winnerDrawOfPrior. The implication is after choosing u, so no
   uniform hypothesis over all possible fallback choices is needed.

This removes the separate simultaneous sampling assumption in
NonceWinnerStatus2752. Room on W is exactly what remains for this readout.
For an existing concrete S, any proof that S.d = W allows direct use of
S.readout and S.back by substitution. No equality between two choices
of back is asserted. The R.14.1 column law and actual PriorRelease remain open.
