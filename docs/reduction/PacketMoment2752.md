# Supplying the Repair moment from the pricing keys

Specialize ChainPacket at 92630c1059 to the actual singleRoll inputs
in Uniform2754ChainRepairGapSliceBill. In AnyCut.Forest, write

```lean
def packetRows (j : ℕ) (g : Fin n → Status) (d : Fin n → ℤ) :=
  fun a => packetKey j (d a) (g a)

theorem Packet.key_moment (p : Packet k A w (4*b+c) M g d inner) (hc : c < 4)
    (t : Change b c g₀ g T) (h : ℕ) (q : ℚ) (hq : 0 ≤ q) :
    probability (history (onCore k ∘ A)) *
      orderedCost univ (fun a => ((packetRows (4*b+c) g d a).1 : ℚ)*q) h ≤
    (∏ a, M a / (Fintype.card (Core k):ℚ)) * Envelope.coeff n
      (Envelope.rates (high b c g₀ T.card) (mid b c g₀ T.card)
        (recent b c g₀ T.card)) h * q^h
```

The first projection as a rational is packetPrice by funext and
Packet.key. The second projection is tier in the same way. Rewrite
Change.count and Change.all to get the three filter bounds at
thresholds 4, 2 and 1 for the second projection. Conversely the
three bounds on this projection suffice for Packet.moment by the
same equality. Apply it and rewrite the objective with the first
projection. The caps retain the old g₀ and the exact change set.

For the production singleRoll reproduce its proof, using key_moment
at q = degreeScale k.val (4*b+c+1)/2048 with the original positivity
argument. Rewrite the first projection back once at the roster
boundary. Multiply by twice the nonnegative volume and reassociate
as before. The result has exactly the singleRoll statement, preserving
the original factor two, probability, and partFee at 0 extra μG.
The pricing key cannot replace the original packet in Change or the
roster. No cardinality bound on physically reachable states is needed.
