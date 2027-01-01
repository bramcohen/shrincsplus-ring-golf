# Computing the Terminal maximum and product

At f0c3020d9 in Reuse.Later.Six use [direct rows](TerminalRate2752.md)
and the following finite menu. A price is taken after the row is
applied. All exits of the chosen action use that same action.

```lean
abbrev MenuKey (q : ℕ) :=
  Fin (q+1) × Fin (q+1) × Fin (q+1) × Fin 4 × Fin 4

def menuValue (u b q : ℕ) (F : CountFee) (h : Bool) (k : ℕ)
    (a : MenuKey q) : ℕ :=
  let (x,y,z,ty,tz) := a
  if k+x.val+y.val+z.val ≤ q ∧ (y.val=0 → ty.val=0) ∧ (z.val=0 → tz.val=0) then
    ∑ t ∈ exits q, rateRow u b q h ⟨k,x,y,z,0,ty,tz⟩ t * F t.1 t.2
  else 0

def menuApply (u b q : ℕ) (F : CountFee) : CountFee :=
  fun h k => univ.sup (menuValue u b q F h k)

theorem menu_iff (u b q : ℕ) (F G : CountFee) :
    TaggedCount u b q F G ↔ ∀ h k, menuApply u b q F h k ≤ G h k

def menuProduct (u q : ℕ) : List ℕ → CountFee → CountFee
  | [], F => F
  | b :: bs, F => menuProduct u q bs (menuApply u b q F)

theorem menu_chain (u q : ℕ) (bs : List ℕ) (V : ℕ → CountFee)
    (ch : Chain u q bs V) :
    Vle (menuProduct u q bs (V 0)) (V bs.length)
```

To prove menu_iff, bound the supremum by bounding each tuple.
An invalid tuple gives zero, always below the natural target. A legal
tuple forces k ≤ q and hence supplies the missing finite index.
Use countRun_rateRow backwards, then the TaggedCount hypothesis.
Conversely insert the specified legal tuple by le_sup and rewrite
its value by the same identity. In particular when k > q the maximum
is zero and no spurious constraint is introduced.

For monotonicity of menuApply, take the exact step from the larger
input to its own menuApply by menu_iff and reflexivity. Invoke
step_mono_left and convert back. For menu_chain induct on bs with
V generalized, strengthening V 0 to any F below V 0. The head
maximum at F is below V 1 by step_mono_left and menu_iff. For the
remaining labels use the tail chain m ↦ V (m+1), since getD at
m+1 on the cons is getD at m on its tail. At nil return the initial
inequality. Thus any existing Reach gives the product bound by
substituting its two endpoint equalities. In particular take
terminal16, terminal32 and terminal64 with the exact sixSeed, labels
[6,5,4,3,2,1] and their existing Rec fees at 6.

This shows the computed product is at most the existing checkpoints.
It does not assume all the checkpoints are optimal. The minimum is
attainable by taking the menuApply step at every index. There is zero
additional μG because the legal row predicates are equivalent and the
old endpoints remain valid. This is a semantic pilot. The exhaustive
menu contains many illegal tuples, so time and byte savings require
an evaluator that skips them.
