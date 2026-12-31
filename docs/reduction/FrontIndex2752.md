# Generating the Selection dictionary without a second table witness

Extend [FrontSelect](FrontSelect2752.md) in Recorded.SelCheck at
68153d925 with the opens from RetainedSelectionCheck. Number positions
in the original polynomial, including repeated exponents and skipped
terms. The position is independent of the prescription.

```lean
def dictionary (T : Terms) := (T.map fun t => expo t.1).toArray
def makeCol (k : List ℕ) : ℕ → Terms → Indexed
  | _, [] => []
  | i, t :: ts =>
    let rest := makeCol k (i+1) ts
    if leList k (expo t.1) then (coef k t,i) :: rest else rest
def makeTab (T : Terms) : IndexTab :=
  (comps 8 4).map fun k => (k,makeCol k 0 T)

theorem decode_make (D : Array Exponents) (k : List ℕ) (T : Terms) (i : ℕ)
    (h : ∀ j, j < T.length → D[i+j]? = (T.map fun t => expo t.1)[j]?) :
    decodeCol D (makeCol k i T) = entriesOf T k

theorem decode_table (T : Terms) :
    decodeTab (dictionary T) (makeTab T) = table T

theorem selection_index {e j : ℕ} {b : Bool} {s : ℕ} {T : Terms}
    (hT : FirstCover.Refresh.termList TK 29 Wave.cap29 Q29.u Q29.d s = T)
    (hs : small T = true)
    (hr : shortTab ((dictionary T).map (mono (askY e j b s))) (makeTab T) e j b s = true) :
    Selection e j b s
```

Induct on T generalizing i. For a cons the index zero equation
recovers the head exponent. The equation at j+1 supplies the tail
condition by (i+1)+j = i+(j+1). The same test in makeCol and
entriesOf keeps or skips the head, always incrementing the index.
At the root every lookup is correct by the toArray and map laws.
Apply the first result under map for the 495 prescriptions.
Finally short_eq and decode_table give the rowTab premise for
selection_of with reflexive table equality. This removes an entire
class of numeral witnesses. It preserves small and the termList
identity as obligations, and makes no kernel performance claim.
