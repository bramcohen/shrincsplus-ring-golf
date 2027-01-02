# One physical pair across compressed entering counts

Use InteriorFold.Bands.Dated. PhysicalStep requires a single PhysicalRow
at a compressed key, even when several states or entering counts share
that key. Checking Fits separately for every possible state is insufficient.
For example allowance (0,0,1) admits both (1,0) and (0,1). A common
componentwise upper pair would have sum at least two. Summing all
requirements can also be unnecessarily expensive. With (0,0,1), the
two different requirements (1,0) and (1/2,0) admit a common maximum
although their sum fails.

For each key collect a nonempty finite list of required pairs as a
finset. A zero pair can represent an unused key. The criterion below
is exact for this aggregation and keeps any number of duplicated
requirements free.

```lean
abbrev Needs := ℕ → ℕ → ℕ → ℕ → ℕ → Bool → Finset Pair
def Populated (N : Needs) : Prop := ∀ b f d n h m, (N b f d n h m).Nonempty
def Cross (S : Finset Pair) (a : Allowance) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, Fits ⟨p.left,q.right⟩ a

theorem cross_iff (S : Finset Pair) (ne : S.Nonempty) (a : Allowance) :
    Cross S a ↔ Fits (peak S ne) a

def RawPaid (c : Case) (a : Data) (N : Needs) : Prop :=
  ∀ b < 11, ∀ x ∈ a.flags b, ∀ p ∈ (0,x.plain)::(flagSrc c b x).locals,
    ∀ n h m, Cross (N b x.f p.1 n h m) (rawFee a.den h m p.2 n)

theorem entryPaid (k : Fin 3) (q : ℕ) (c : Case) (a : Data) (N : Needs)
    (live : Populated N) (paid : RawPaid c a N) :
    EntryFit a.den (inputs k q c a).blocks (envelope N live)
```

Define peak by taking the maximum of each projection separately.
Every pair lies below it. Choose a maximizer for the left and a
possibly different maximizer for the right. Cross applied to these
two witnesses gives Fits of the peak. Conversely each mixed pair
is bounded componentwise by the peak and Fits is downward closed
in its first argument. Thus any common upper pair that fits forces
the same cross test.

Define envelope pointwise by peak. Define rawFee by the right hand
side of Gather.matrixFees at mk, retaining both range tests.
For any calendar index i with an actual block, i < 11 and atBlock
identifies its source as 10−i. Pull back its flag through both maps
and its operation through either the plain head or a translated
local. These operations have identical mode keys and are exactly
matrix mk applied to the source MatIn. Rewrite by matrixFees and
apply cross_iff to that source operation. This handles repeated
mode keys and absent rows without requiring any injectivity.
The remaining physical work is to put each sidePair in its finite
set and pay the crossed inequalities from core and tail weights.
