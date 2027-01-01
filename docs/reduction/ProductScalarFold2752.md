# Generating an accepted Product scalar page by construction

Use Uniform2752FinalPProductScalarV2, open Uniform2754,
Uniform2754.ChainDetailed.Product, Uniform2754.Small.Packed and
Short2755.Primary.RootGame.Alias29. Keep the checked fullLow template
premise of fullRadius_of_cellScalar and scalarRootBound_of_cellScalar.
The following proof removes the need to verify literal continuations.
It also removes a second verification of generated radius values when
the generated function itself is used in rawOffersExact.

In checkRowStep copy the let bindings through pMax verbatim into
numerator, replacing fullLow by L. Its output is the left argument
of natLeBool. Use the same right-hand factor as that checker.

```lean
def numerator (L : Uniform2754.Small.Packed.Low)
    (u b q : ℕ) (nextT : ℕ → ℕ) (k' : ℕ) : ℕ :=
  let N := q - k'
  let p := Uniform2754.Small.Packed.num u b
  let d_rate := Uniform2754.Small.Packed.den u b
  let yMat : List (List ℕ) :=
    List.ofFn (n := N + 1) fun m =>
      List.ofFn (n := q + 1) fun idx =>
        yInt L u b q k' m.val idx.val
  let cMat : List (List ℕ) :=
    List.ofFn (n := N + 1) fun w =>
      List.ofFn (n := N + 1) fun m =>
        selWeightInt p d_rate N w.val m.val
  let pMax (idx : ℕ) : ℕ :=
    maxOverW (fun w =>
      let cw := cMat.getD w []
      Uniform2754.Small.Packed.totalN
        (fun m => cw.getD m 0 * (yMat.getD m []).getD idx 0) (N + 1)) N
  totalN (fun idx => pMax idx * nextT idx) (q + 1)

def divisor (u b q k : Nat) :=
  den u b ^ (q-k) * 111 ^ (q-k) * yCommonDen u b q k

abbrev Line := Nat → Nat
def keep (q : Nat) (f : Line) : Line :=
  let bank := ((List.range (q+1)).map f).toArray
  fun k => if k < q+1 then bank[k]?.getD 0 else f k

theorem keep_eq (q : Nat) (f : Line) : keep q f = f

variable (L : Small.Packed.Low) (q u : Nat)

def advance (b : Nat) (v : Line) : Line :=
  keep q fun k => ceilDiv (numerator L u b q v k) (divisor u b q k)

theorem advance_ok (hu : Reentry.Width u) (b : Nat) (hb : b < 11) (v : Line) :
    checkBlockStep L q u b (advance L q u b v) v = true

def stack : Nat → Nat → Line
  | 0 => fun _ => keep q fun k => ChainGuard.seed k (q-k)
  | d+1 =>
    let earlier := stack d
    let b := 10-d
    let v := advance L q u b (earlier (b+1))
    fun j => if j = b then v else earlier j

theorem stack_ok (hu : Reentry.Width u) (d : Nat) (hd : d ≤ 11) :
    stack L q u d 11 = (fun k => ChainGuard.seed k (q-k)) ∧
    ∀ b, b < 11 → 11 ≤ b+d →
      checkBlockStep L q u b (stack L q u d b) (stack L q u d (b+1)) = true

def radii (V : Nat → Line) (u b k m : Nat) :=
  rounded (L (shape u b) k m) (V (b+1)) (k+m) (fullDenom u b k m)

theorem generated_ok (hu : Reentry.Width u) :
    let V := stack L q u 11
    checkCellScalar L q u V (V 0) (radii L V u) = true
```

For keep_eq use functional extensionality. On a hit, toArray and map
preserve the range lookup at k. The fallback agrees on every miss.
For advance_ok apply List.all_eq_true and natLeBool_iff, erase keep
and apply ceil_bound using denom_rate and yCommonDen_pos. This is
the original **maximum per exit**. Exchanging that maximum with the
sum against v changes the checker.

For stack_ok induct on d. At zero there are no checked steps. At d+1
the new index is 10−d. The terminal row remains unchanged. At the
new index the next row is the previous stack at 11−d, so advance_ok
applies. Every larger index and its successor are unchanged and meet
the induction hypothesis. At d=11 all eleven steps hold. In
generated_ok the terminal test follows by equality, the high-root
test by reflexivity even if the condition is false, and every
radius comparison has identical sides. This construction therefore
fills the **entire** checkCellScalar hypothesis. It does not imply
that replacing V and radii inside downstream pages is cheap in
kernel reduction. Share the stack outside every offer loop.

## Exact witness replay

Run [ProductScalarFold2752.py](scripts/ProductScalarFold2752.py) on
src at 06edbfa74120a6f9eeb05b08af9955883157f93e with generated
Uniform2754ChainGuardSeeds.lean of SHA256
f0612b8b5b638ff46bfde45b6a545d14308ea6e9bc9c133120ce91206d7bbb93.
All 8,616 page literals in descending block and center order agree
with the Python recurrence, along with 55,253 radius positions and
361 high-root entries across 40 cells. The observed valT spans total
1,220,680 bytes. They include declaration text through trailing
material before the next theorem or options, excluding trailing
whitespace. This is a size opportunity, with zero premium on the
replayed grid and no booked size or build credit. Output SHA256
d1224d6b547171ebf408c78386d96b940e2b74927361857171244fc1a59005c2.
