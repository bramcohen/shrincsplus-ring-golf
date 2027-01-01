# The first live node of a physical chain

W21.148 implements the polynomial step of NonceBuilder2752 at a13dfba9c.
Keep the arbitrary difference flag and expose the packet and body.

~~~lean
theorem chainStart {l : Layer} {h : Hash} {flag : Word}
    {n d f coeff : ℕ} {s t : MachineState} {co : List ℕ}
    (q : Chain l h flag n d s t) (hd : d < chains l)
    (cs : LeafPoly.Coefficients s n coeff) (same : coefsOf n coeff = co)
    (ix : s.getReg .x27 = BitVec.ofNat 64 (f%12))
    (digit : s.getReg .x9 = BitVec.ofNat 64 d) :
    ∃ v, PacketExit l s v ∧ Body l h flag d v t ∧ live v (startOf co f d)
~~~

Use q.setup and the evaluation point calculation of MarkLaw.chain
with i = f%12. Since d < 22 this point is at most 264. Apply
horner_exact with cs, rewrite by same and apply value_encode
to the result of polyAt_lt. In particular the natural value of
the accumulator is below 2^129. Its top limb is at most one and
the three limbs combine to the specified 129-bit startOf value,
exactly the two clauses of live. There is no existential choice
of a different starting value. Instantiate same with
physicalCoefficients after passing the seed through the builder.
