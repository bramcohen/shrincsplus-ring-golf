# Proving the source fields from checked suppliers at 2,752

These are proposed terms inside the Source2752 namespace of
`RetainSource2752.py --emit`, after stageOfGuard. They go in the
reverse direction to the receipt and storage projections there.
A [WalkPort](WalkPort2752.md) StreamInput proves the specified
guard on the actual state, and any Receipt proves the required
sum of ceilings. Thus using cached stream witnesses or larger
individual ticket allowances does not require weakening Evidence.
The terms have not been built.

```lean
theorem guardOfSaved {s : Setup} {j : ℕ} (r : StreamInput s j) :
    guard s j := by
  refine ⟨r.afterStep.passed j (Nat.lt_succ_self j), ?_⟩
  intro k
  rw [← r.beforeStep.seen, ← r.beforeStep.costs]
  have v := r.fits k
  rw [← r.listEq] at v
  simpa [getElem!_pos, show k.val < s.q+1 from k.isLt] using v

theorem stageOfSaved {s : Setup} {j : ℕ} (r : StreamInput s j) :
    AtStage s j :=
  stageOfGuard (guardOfSaved r)

theorem billOfReceipt {S : Thresholds} {t : Fin 28} {i : Fin 3} {n : ℕ}
    (r : Receipt S t i n) : bill S t i ≤ n := by
  unfold bill
  refine le_trans (sum_le_sum ?_) r.room
  intro p hp
  unfold ticks
  exact Nat.ceil_le.mpr ((le_div_iff₀ (by positivity)).mp (r.paid p hp))

theorem directOfRatio {t : Fin 28} {a b n : ℕ}
    (hb : 0 < b) (bound : zRow t ≤ (a : ℚ)/b)
    (check : a * 2^71 ≤ n * b) : zRow t ≤ (n : ℚ)/2^71 := by
  apply bound.trans
  rw [div_le_div_iff₀ (by exact_mod_cast hb) (by positivity)]
  exact_mod_cast check
```

The list step is the same as in
[grossAll](../../src/Uniform2754ChainRadiusProofJointShiftLightGross.lean).
For the first late pair use r : StreamInput (setup cuts20 19 0) 0.
The guard uses the passed field at stage one and the list and debt at
stage zero. The two rewrite steps use the equalities in Saved, so
no proposition comparing the external replay with the source state
occurs in the result. For the first width take r : Receipt cuts6 5 0
180423. The division in paid is by the positive rational 10⁹,
so each natural ceiling is bounded by the corresponding integer
allowance. For directOfRatio the premise bound must refer to the
actual zRow. An imported integer table can settle check only.

To fill Load20, for example, use the direct term, three
billOfReceipt terms in order 16,32,64, then 18 guardOfSaved terms
with j varying fastest. Use exactly the cuts20 definition for both
receipt and stream inputs. The saved state proofs, numerical
ticket inequalities and direct rate bounds are still needed.
