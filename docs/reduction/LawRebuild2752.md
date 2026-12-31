# Regenerate all fourteen retained arithmetic tables

Read the verified rank profile tables before building the arithmetic
trees. Split the profile data and the executable evaluator away from the
proof module that consumes Arithmetic. Materialize each proposal once.
Keep all original segment, box and action inequalities on the proposal.

For each book and mask, the multiplicity and five affine polynomials are
the 172-bit fields of data. Write X = 2^800. Each factor is a+bX.
For the required factor use one or the specified position. For the
free factor sum no positions, the final two, or all four according to
the book. Widen the original 16-bit limbs before addition. In book 3
mask 1 profile 7 the constants 28350,24300,16200,0 sum to 68850.
Adding in 16-bit lanes would falsely carry into the linear term.

From the multiplicity times the required factor successively multiply
by the start factor along c and by the free factor along m. Induction
gives the corresponding powers in fastSum. Reduction modulo X^H after
each product preserves all requested digits by the multiplication law
for residues. Sum over profiles. Coefficients are nonnegative and their
sum is bounded by 2025 · (16 · 2025)^48 · 4^14 < X, using c ≤ 33,
m ≤ 14 and at most one required factor. Thus no carry reaches another
coefficient. Invert the four mask bits in descending order exactly as
in Masks.unpack. Divide after multiplying by 2^320 with upward rounding
and the original denominator. These are the sixteen rowValue integers.

For a group let M be their maximum and w the existing width. Use
e = (log2 M + 1) − w in naturals. For a value v write its w-bit
quotient under division by 2^e, with one mark iff v is positive.
Exact positive multiples also carry this mark. Place the exponent after
the sixteen fields in nine bits. The group stride is 16(w+1)+9.

```lean
def exponent (M w : Nat) := Nat.log2 M + 1 - w
def code (v e w : Nat) := v / 2^e + if v = 0 then 0 else 2^w

theorem fits (v M w : Nat) (hv : v ≤ M) :
    v / 2^(exponent M w) < 2^w

theorem enclosure (v M w cap : Nat) (hv : v ≤ M) (hw : 0 < w)
    (hc : M ≤ cap) :
    let e := exponent M w
    let x := code v e w
    let a := x % 2^w * 2^e
    let b := a + x / 2^w * (2^e-1)
    a ≤ v ∧ v ≤ b ∧ b ≤ 2*cap
```

Indeed M < 2^(log2 M + 1) ≤ 2^(w+e) proves fits. For zero the
interval is zero. Otherwise division of the marked field recovers one
and the remainder recovers the quotient. Euclidean division puts v in
the stated interval. As w is positive, e ≤ log2 M and 2^e ≤ M, so
the upper endpoint is at most v + M. The installed cap is at most
2^320, hence e fits in nine bits.

Run scripts/LawRebuild2752.py on src at 1b6c24256. All 2,697 whole
leaves agree, covering 35,265 groups and 564,240 fields. SHA-256 of
the lines of box number, leaf index and lowercase hexadecimal value is
`e5e21fef5e9bb043976c1f47ade1c3019a76113090f468bf066d88c350621ec9`.
No precomputed exponent or mark is read to generate a leaf.

The 14 tree definitions occupy 4,512,564 raw bytes of 5,462,506. Their
removal leaves 949,942 raw bytes before replacement code, compared with
2,767,777 already discounted. Reserve 32,768 B provisionally for the
builder and wrappers. With donor 84,789 and rank 274,751 this is
1,342,250 B, still 47,871 B over the stage target. Do not subtract
previous LawBox compression a second time. No measured CPU saving.
