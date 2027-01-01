# Sharing relaxed suffix bounds through the Front route

Work in Uniform2752FrontReach with the imports of Uniform2752FrontSplit.
Use the same opens as FrontReach and FrontStream, plus Uniform2752FrontBuckets.
The recursion in [Reach](FrontReach2752.md) specifies a lower bound but
calling it afresh for each prefix can enumerate entire suffix trees.
Share both Boolean columns and the previous layers.

```lean
abbrev Board := Nat → Bool → Nat
def remember (F : Board) : Board :=
  let A := ((List.range (NA+1)).map fun l => (F l false, F l true)).toArray
  fun l z => if l < NA+1 then
    let x := A[l]?.getD (0,0)
    if z then x.2 else x.1
  else F l z

theorem remember_eq (F : Board) : remember F = F

def boards : Nat → Nat → Board
  | 0 =>
    let B := remember fun l _ => width - hiOf l
    fun d => if d = 0 then B else lower d
  | n+1 =>
    let prev := boards n
    let P := prev n
    let B := remember fun l z =>
      ((List.range NA).map fun j =>
        if ok l 0 z j then lo j - hiOf l + P (j+1) (z || age j == 0)
        else width - hiOf l).foldr min (width - hiOf l)
    fun d => if d = n+1 then B else prev d

theorem boards_eq (n : Nat) : boards n = lower
```

For remember_eq use function extensionality twice. Outside the range
the fallback is exact. Inside, toArray preserves optional indexing,
map commutes with it, and the l-th element of range is l. Split the
flag to project the required component. For boards_eq induct on n.
At each layer, apply extensionality in d, l and z. For the new depth
erase remember by remember_eq, substitute the induction equality
when there is a previous layer, then use the defining equation of
lower. All other depths inherit the entire previous function, including
the exact fallback above the current depth. This avoids a partial
invariant and permits rewriting inside flatMap.

```lean
def search (C : Nat → Board) : Nat → Nat → Nat → Bool → Nat → List (List Nat)
  | 0, l, _, _, g => if g + (width - hiOf l) ≤ MAXG then [[]] else []
  | d+1, l, p, z, g => (if g + (width - hiOf l) ≤ MAXG then [[]] else []) ++
      (List.range NA).flatMap fun j =>
        if ok l p z j = true ∧
          g + (lo j - hiOf l) + C d (j+1) (z || age j == 0) ≤ MAXG then
          (search C d (j+1) (childPrior1 l) (z || age j == 0)
            (g + (lo j - hiOf l))).map (j :: ·)
        else []

theorem search_eq (d l p : Nat) (z : Bool) (g : Nat) :
    search lower d l p z g = generate d l p z g

def memoPaths := search (boards (MAXM-1)) MAXM 0 0 false 0
theorem memo_eq : memoPaths = shortSets

def memoCandidates := memoPaths.filter fun p => !(p.length == 3 && gapOf p == 0)
theorem candidates_eq : memoCandidates = candidates

def memoStream (col : Nat) :=
  (memoCandidates.filter fun p => colOfA arcsL p == col).flatMap emit

theorem extra_memo (code : BinKey → Nat) (n q r : Nat)
    (caps : List Nat) (i h col : Nat) :
    extraRef q r caps i h col =
      routed (rawG q r caps i h) n ((memoStream col).map (tag code))
```

For search_eq induct on depth generalizing every dynamic argument.
The recursive lists agree under map by induction. Both guards and
the initial stop list are identical. Rewrite boards_eq, search_eq and
paths_eq for memo_eq. Rewrite shortSets_eq, gapOf, gap_eq and arcs_eq
under the exclusion filter for candidates_eq. The final equality now
follows from extra_routed since filtering by column and emitting each
record preserve list equality, including order and multiplicities.

Every query in the depth-five call has depth 0 through 4 and index
j+1 with j below 69. Thus the dense construction has 5 × 70 × 2
slots, with 69 alternatives per index
and flag value at the four noninitial layers (38,640 alternatives in
total). This counts the defining iterations under sharing. It is
neither a runtime measurement nor a certificate of the closed prices.
