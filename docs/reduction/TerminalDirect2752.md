# Terminal certificates without archived recurrence inputs

At cee444f0a the SixRecAll text refers to additional Rec16, Rec32
and Rec64 modules. Among the corresponding source paths at that tip
only SixRec16A and SixRecAll are present. The endpoint comparisons in
[TerminalMenu](TerminalMenu2752.md) are conditional on having the old
certificates available. The [two-row result](TerminalTwo2752.md)
permits a direct replacement. It does not require the old six-step
validity proofs.

In Reuse.Later.Six at 7bca73955 define

```lean
abbrev PairCheck (u b q : ℕ) (F G : CountFee) :=
  ∀ k : Fin (q+1), ∀ h : Bool,
    max (countRun u b q F h (peakWindow q k.val (min 1 (q-k.val))))
        (countRun u b q F h (peakWindow q k.val (min 2 (q-k.val)))) ≤ G h k.val

theorem pairCheck_iff (u b q : ℕ) (F G : CountFee) (hu : 2 ≤ u) :
    PairCheck u b q F G ↔ TaggedCount u b q F G
```

Apply tagged_two with three_hs. Convert the bounded natural index
to Fin using k ≤ q iff k < q+1. There is no approximation in this
check. A check for each input pair (W m,W (m+1)) at b = 6−m directly
supplies the steps argument of TaggedOK.readyInvoice. Keep the old
ReadyEnd, small-lane prices and load bounds. This proves TaggedOK for
the supplied W without assuming an existing TaggedOK. Eight scaled
inequalities for this W now give WidthBound by its constructor.

For the alternative computation using the full menu as a reference
replace BlockFold.Step with TaggedCount, Chain with its pointwise
definition over getD, and Vle with pointwise comparison MenuLe.
The only order lemma needed is

```lean
theorem menu_mono_left {u b q : ℕ} {F F' G : CountFee}
    (le : MenuLe F F') (s : TaggedCount u b q F' G) :
    TaggedCount u b q F G
```

Take the same guards and window on both sides, rewrite both countRun
terms by countRun_rateRow and apply termwise monotonicity of natural
multiplication. The former chain and trace inductions are then unchanged.
The generic chain result can recover each archived endpoint comparison
once its chain is supplied. Direct checks and generic comparisons each
add 0 μG. Use a single theorem quantified over q, with no load-specific
module required.
