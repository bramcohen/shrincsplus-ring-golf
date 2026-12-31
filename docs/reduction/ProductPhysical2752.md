# Generated Product inputs at the physical boundary

Work in Uniform2754.ChainDetailed.Product.Generated with CellCommon,
SharedEBank, Uniform2752ProductBanks, Uniform2752ProductScalarFold and
Uniform2752ProductFold open. Keep all five state coordinates.

```lean
def fees (q : Nat) := NatBank.build (expand q (vector q)) 12 0 1
def G (q : Nat) (s : Mix.State) (r : Nat) : ℚ :=
  (guardNumWith q (fees q) s r : ℚ) / guardDen q s
def rad (q u : Nat) := radii low (stack low q u 11) u
def O (q u : Nat) := exactOffersOf q u (rad q u) (row u q) sharedEBank

theorem guard_eq (q : Nat) : G q = bankG q

theorem terminal (k : Fin 3) (q : Nat) :
    ∀ s, Supported q 11 s → ∀ r, r ≤ 48 →
      CstPhysV2 k q (O q (Event.width k)) 11 s r ≤ G q s r

theorem physical (k : Fin 3) (q : Nat) (h : OffersOK q (O q (Event.width k))) :
    Model q (roundOffers (O q (Event.width k))) (G q)
      (CstPhysV2 k q (O q (Event.width k)))

theorem entry {k : Fin 3} (hk : k.val = 0 ∨ k.val = 1)
    {q : Nat} (hq2 : 2 ≤ q) (hq28 : q ≤ 28)
    (j : Fin q) (hj : j.val < 8) {r : Nat} (hr : r ≤ 48) :
    Reentry.fee1 (nuLawProd k q (j.val + 1)) (Reentry.ZProd k q)
      (Reentry.Th (CellCommon.t16Of k) r) ≤
    Load.unitCap k * (CellCommon.scRoot (Event.width k) q j *
      CstPhysV2 k q (O q (Event.width k)) 0 (CellCommon.rsRoot j) r)
```

Expand fees and substitute bank_eq under the guard numerator. This identifies
the entire terminal function, so cstPhysV2_bank proves terminal for every
supported state and modelRecurV2_bank gives physical under exactly OffersOK.
For entry use StepsR.Narrow.rootCost_of_exactOffersOf with low_ok, the
eleven-step generated_ok at widthOK k, quota_ok and the instance from
ProductRankPaid. The instance concerns the very bank read by O. No bound on
a different choice of successors is transferred. Entry does not use physical
or assume OffersOK. The remaining obligation for physical is the support
of every actual raw item, beyond the conditional individual edge lemma.
Neither conclusion yet compares a numerical page to the target budget.
