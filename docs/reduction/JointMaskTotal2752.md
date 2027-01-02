# Guard for the packed mask totals (6.2.2.13)

Use Atom, emit and counts from JointDigits. For v a list of natural
numbers write read s h v for v.map (fun x => (x >>> (s*h)) % 2^s).

    theorem maskTotal (xs : List Atom) (s h : Nat)
        (bound : (xs.map fun x => x.2.2).sum < 2^s) :
        let raw := tab (mass (emit (2^s) xs) 0)
        ∃ direct, pack raw = some direct ∧
          read s h direct = tab (mass (counts h xs) 15) ∧
          (read s h direct).foldl (· + ·) 0 =
            (raw.getD 0 0 >>> (s*h)) % 2^s

Use invert for the witness, readMass at d=15 on the image of every
index and at d=0 for the total. To prove conservation separately for
any weighted mask list, a single mask j contributes hit j 0 0 = 1,
and the list tab (hit j 15) sums to 1 as exactly i=j matches. Check
this identity on the 16 possible j, then use distributivity of list
sum and induction on the observations. Convert the sum to foldl by
generalizing the starting accumulator. This discharges the guard at
every h in Core.masks once the equality for raw is supplied. When
applying this to a truncated grid, xs must already exclude degrees
above the exit cap. Congruence of raw alone would not justify the
subtraction guard.
