# Which upper words are visible?

For §9.2.2 use the namespace and opens of Uniform2752CoupledUpper
at def48c692. The first lemma compares dispatch before introducing a
dependent cell. The remaining lemmas also work when the upper records
themselves differ.

```lean
variable {sz : Sizes} {K : Type} {m : ℕ}

theorem gateOther_eq_of_columns {F G : Fin m → Family sz K}
    {b c : Query → BitVec 256} (fam : F = G) (bg : b = c) :
    gateOther F b = gateOther G c

def UData.showsWord (U : UData sz) (es : History sz) (q : Query) : Prop :=
  (U.chain q ∧ U.uavail es q = true ∧ U.phys q) ∨
  (¬ U.chain q ∧ U.fixedP q)

theorem UData.answer_form (U : UData sz) (es : History sz) (q : Query) :
    U.ans es q = if U.showsWord es q then some (U.W q) else none

theorem UData.answer_eq_iff (U V : UData sz) (es : History sz) (q : Query) :
    U.ans es q = V.ans es q ↔
      (U.showsWord es q ↔ V.showsWord es q) ∧
      (U.showsWord es q → U.W q = V.W q)
```

Substitute G and c in the first claim. Reflexivity compares functions
on every history, query and view. The none branch returns the identical
background word. In the some branch both calls use the very same cell
and family answer, including ring, middle, recurrence and upper.
Apply this lemma to the last two components of same_columns or row_columns.

For answer_form split on chain. With chain true the second disjunct
vanishes. If unavailable the answer is none, as it is for an available
nonphysical cell. For an available physical cell it is some of W.
With chain false only the fixed test remains, yielding none when false
and some of W when true. For answer_eq_iff rewrite both answers and
split on the two visibility propositions. With both true use injectivity
of some. With exactly one true use disjointness of some and none.
With both false the equality is reflexive and the implication vacuous.
For example two nonchain nonfixed records may return none at q even
with constant words 0 and 1 respectively. Unconditional word equality
would fail in that example.
