# Rounding arbitrary Interior suffixes

Use namespace Uniform2752InteriorBandTargets, opening
Uniform2752InteriorBandValue, over InteriorBandTargets. Keep the
following relations as abbreviations. Comparing only the values at
present flags would be insufficient, since a missing right flag
falls back to the left while a present zero vector does not.

```lean
abbrev PairLE (p : ℚ × ℚ) (v : ℕ × ℕ) := p.1 ≤ v.1 ∧ p.2 ≤ v.2
abbrev VecLE := List.Forall₂ PairLE
abbrev KeysLE {α β : Type} (R : α → β → Prop) :=
  List.Forall₂ (fun a : ℕ × α => fun b : ℕ × β => a.1 = b.1 ∧ R a.2 b.2)
abbrev FlagsLE := KeysLE VecLE
abbrev ChangesLE := KeysLE FlagsLE
abbrev StateLE (s : QFlags × QChanges) (t : Flags × Changes) :=
  FlagsLE s.1 t.1 ∧ ChangesLE s.2 t.2
```

## Component and flag bounds

```lean
theorem vec_at {v : QVec} {w : Vec} (h : VecLE v w) (i : ℕ) :
    PairLE (qat v i) (at0 w i)
theorem read_le {V : QFlags} {W : Flags} (h : FlagsLE V W) (f : ℕ)
    {v : QVec} {w : Vec} (base : VecLE v w) :
    VecLE ((qlookup V f).getD v) ((lookup W f).getD w)
theorem adv_le {V : QFlags} {W : Flags} (h : FlagsLE V W) (op : Op) (f : ℕ) :
    VecLE (qadvance op V f) (advance op W f)
theorem scale_le {v : QVec} {w : Vec} (h : VecLE v w) (d : ℕ) :
    VecLE (qscale d v) (rounded d w)
theorem mix_le {V : QFlags} {W : Flags} (h : FlagsLE V W) (c : ℕ) (m : List ℕ) :
    PairLE (qmixRow V c m) (mixRow W c m)
theorem flag_le {V : QFlags} {W : Flags} {Z : QChanges} {T : Changes}
    (h : FlagsLE V W) (k : ChangesLE Z T) (d f : ℕ) (first : Bool) (fi : FlagIn) :
    let p := qflagStep d f V Z first fi
    let t := flagStep d f W T first fi
    VecLE p.1 t.1 ∧ FlagsLE p.2 t.2
```

For vec_at induct on paired lists and split the index. For read_le
induct on the keys, testing the common head against f. Use read_le
with empty defaults for the left child, then with these left vectors
as defaults for the right child. For each matrix row use a fold
induction with arbitrary related initial accumulator pairs. All six
weighted terms preserve inequalities by nonnegative natural factors
and max_le_max. Cast natural sums and products into rationals first.
Apply this argument along the common row list for adv_le. For scale_le
each rational coordinate x ≤ n gives x/d ≤ cdiv n d. If d is zero
both divided values are zero. Otherwise n ≤ d·((n+d−1)/d) by
Nat.div_add_mod and Nat.mod_lt on n+d−1. Cast and divide by positive d.
For mix_le induct on h with related accumulator pairs, using vec_at
and multiplication by the same natural weight at each key.

For flag_le relate the two extra lists by FlagsLE. Map over paired
changes using adv_le for each pair of child flag lists, then append
the common local keys with adv_le on h. If first, prepend the common
key zero with the plain advance, use mix_le over the same zipIdx rows
and scale_le at d·f. The carried lists are empty. Otherwise use
scale_le at d on the plain vectors and on the paired extra lists.

## Changes and suffixes

```lean
theorem add_le_changes {Z : QChanges} {T : Changes} (h : ChangesLE Z T)
    (a f : ℕ) {v : QVec} {w : Vec} (hv : VecLE v w) :
    ChangesLE (qaddChange Z a f v) (addChange T a f w)
theorem block_le {s : QFlags × QChanges} {t : Flags × Changes}
    (h : StateLE s t) (d f : ℕ) (B : BlockIn) :
    StateLE (qblockStep d f s B) (blockStep d f t B)
theorem suffix_le (d f : ℕ) (x y : Vec) (bs : List BlockIn) :
    StateLE (bs.foldl (qblockStep d f) ([(0,qvec x),(4,qvec y)],[]))
      (bs.foldl (blockStep d f) ([(0,x),(4,y)],[]))
```

Induct on h to get equality of the isSome tests of find? for the
change key. If both fail append one related singleton. If both
succeed map over h, appending the singleton flag wherever the key
matches. Repeated keys are preserved. For block_le fold over B.flags
with arbitrary StateLE accumulators, keeping the input h fixed.
Append each flag_le result's first projection at the same flag.
Induct on its second projection to apply add_le_changes repeatedly
to the two carried lists. For suffix_le lift block_le through an
arbitrary list with related initial states. Obtain the base relation
by list induction on each terminal vector. No uniqueness, ordering,
nonempty list or positive denominator is required.

To apply at block b take bs equal to p.blocks.take (11-b). The
rational state is p.stateAt b by definition. Read the plain vector
with read_le at empty defaults, then vec_at. This bounds both
components by the rounded suffix coordinates at the first date.
No prefix is included in this rounding step.
