# `raw false f k x y z` of the Run10B2 table, unfolded

`raw := trimStage Profile17B7.data 10 8 2 Run10B3.result` (Uniform2754PairedLowRun10B2, and `Run10B2Cost`).
So `T := Profile17B7.data`, `q := 10`, `D := 8`, `b := 2`, `B := Run10B3.result` (the previous layer).
Points are `x, y, z < 9`, `f < 3`, `k < 6`, `w = false`. Each line gives file:line of the definition.

1. `trimStage T q D b B := memo (fun w f k x y z => …)` — `Uniform2754PairedLowTrim:36`.
   `memo B` — `Alias29ContactsPairTapeCanon:4`: `B` at the point, made canonical with `canon` (`Alias29FastRows:42`).
2. `w = false`, in range `x<9 ∧ y<9 ∧ z<9 ∧ k+size x+size y+size z ≤ q` (`size`: `Alias29ContactsPairTape:5`):
   `n := q-k-size x`
   `L d := canon (clipped n d y) (fun r => lowPay T q D b B f k x r d)`
   value `:= compose 16 b D n y z L (trimHigh T q b B f k)`.
   Out of range: `price registered 16 b q D B f k x y z` — `Alias29ContactsPairTape:62`.
3. `compose u b D n y z L U` — `Alias29ContactsPairTapeColumn:12`:
   `s := width b n`, `R := 2^s`, `M := localMass u b n y z`, `h := den u b`, `cap := M 1 1`,
   `low := lowCol D 0 h n L`, `high := highCol D 0 h n U` (`:9`; `field s a t := (a >>> (s*t)) % 2^s`, `:11`).
   If `cap*(1+low+high) < R`: `roundUp (field s (M (R^(D+1)) (R^D) * lowCol D s h n L) (D*D-1) + H) (h^n)`
   with `H := if high=0 then 0 else field s (M R R * highCol D s h n U) n`. (`roundUp x d := (x+d-1)/d`: `Alias29ContactsPairKernelVector:11`.)
   The `else` branch is not shown in this excerpt (see the file after line 24).
4. `lowPay T q D b B f k x y d e` — `Uniform2754PairedLowCompact:18`: with `g := canon (k+d) (fun a => gain B false (if f=2 then 1 else f) a x y)`
   (`gain`: `Alias29ContactsPairTape:41`), `m := nr k d` (`Alias29ContactsPairKernelVector:6`), `s := stride k d` (`Alias29ContactsPairStride:4`),
   `cap := (T.low k d i).1` where `T.low k d i = (capital registered 16 b k d false i, slab registered 16 b k d false i)`
   (`capital`: `Alias29ContactsPairStride:17`, `slab`: `:14`; this is the `Verified` first conjunct, `Compact:12`):
   if `k<6 ∧ d<D ∧ k+d≤q ∧ x<9 ∧ y<9` then (if `cap=0` then 0, else if `cap * (if b=10 then acc (flat g) m else m*2^208) < 2^s` then
   `roundUp (field s ((T.low k d i).2 * canon (k+d) (fun t => six (365+20*t) g (t+1))) (m*e+(m-1))) (unit b (k+d))` else `slabPay registered 16 b k d false i g e` (`Stride:25`))
   else `sharing registered 16 b B false false f k x y d e` (`Alias29ContactsPairTapeShared:4`).
5. `trimHigh T q b B f k d` — `Uniform2754PairedLowTrim:25`: the high-side twin (`T.high`, `peak (sharing …)` outside `8 ≤ d`, `k<6`, `k+d ≤ q`).
6. `B` enters only through `gain B …`, `sharing … B …` and `simple B …`: reads of the previous layer at other `(f',k',x',y',z')`; the
   recursion depth is the 10 stacked layers (`Run10B3` … `Run10B10`), each `layer q E C V` — `Uniform2754PairedLowSelect:7`.

Not checked: `localMass`, `width`, `den`, `lowCol`, `code`, `lift`, `tag`, `bottom` bodies; the `else` of `compose`.
