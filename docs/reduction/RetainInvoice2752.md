# Terminal monotonicity at the actual wide invoice

Work in Radius with the opens of Uniform2754ChainRadiusProofJointShiftWideMenu
and Uniform2752.RetainMajorant available. Use the paired Window in every
invoice and transport the outside window by copying its seven fields.

```lean
def installedWindow (w : Uniform2752.RetainMajorant.Window) : Paired.Window :=
  ⟨w.k,w.x,w.y,w.z,w.tx,w.ty,w.tz⟩

def growsTag (s t : ℕ) :=
  Paired.budget (Paired.Duty.eraseThree s) ≤
    Paired.budget (Paired.Duty.eraseThree t) ∧ t ≠ 3

def countsTags (w : Paired.Window) (x y z : ℕ) : Paired.Window :=
  ⟨w.k,w.x,w.y,w.z,x,y,z⟩

theorem permits_more (w : Paired.Window) (x y z : ℕ)
    (hx : growsTag w.tx x) (hy : growsTag w.ty y) (hz : growsTag w.tz z)
    (c : Code) (h : permitted w c) : permitted (countsTags w x y z) c

theorem invoice_more (C R : ℕ) (i : Fin 3) (q : ℕ) (d : Fin 4) (inc fst : Bool)
    (w : Paired.Window) (x y z : ℕ)
    (hx : growsTag w.tx x) (hy : growsTag w.ty y) (hz : growsTag w.tz z)
    (hw : ∀ j, JoinedAge.Gate.word (den (Event.width i) 7) (num (Event.width i) 7)
      q w.k w.x w.y w.z w.ty w.tz j ≤
      JoinedAge.Gate.word (den (Event.width i) 7) (num (Event.width i) 7)
      q w.k w.x w.y w.z y z j) :
    WideFinal.invoice C R i q d inc fst w ≤
      WideFinal.invoice C R i q d inc fst (countsTags w x y z)

def terminalFee (C R : ℕ) (i : Fin 3) (q : ℕ) (d : Fin 4) (fst : Bool)
    (hb : ℕ) (w : Uniform2752.RetainMajorant.Window) :=
  WideFinal.invoice C R i q d (decide (hb = 1)) fst (installedWindow w)

theorem fee_bit (C R : ℕ) (i : Fin 3) (q : ℕ) (d : Fin 4) (fst : Bool)
    (hb : ℕ) (_ : hb < 2) (w : Uniform2752.RetainMajorant.Window) (hw : ValidTags w) :
    terminalFee C R i q d fst hb w ≤ terminalFee C R i q d fst hb (bitLift w)

theorem fee_all (C R : ℕ) (i : Fin 3) (q : ℕ) (d : Fin 4) (fst : Bool)
    (hb : ℕ) (hh : hb < 2) (w : Uniform2752.RetainMajorant.Window) (hw : ValidTags w) :
    terminalFee C R i q d fst hb w ≤ terminalFee C R i q d fst hb (taglessLift w)
```

For any code c split on tier c equal to one, two or neither. The
corresponding tag budget increases and the target tag cannot be three.
Hence both conjuncts of permitted hold. Destructure billFlag. Keep
the hot, warm, cold and combined capacities and the date constraint
verbatim. Apply permits_more to each of its six implications. The
entry itself reads only the four counts because upperProfile has no
tag dependence. Each old candidate therefore costs exactly the same
in the enlarged supremum. The other multiplicand rowWeight uses
precisely JoinedAge.Gate.word by word_eq. The lane guard and both
powers agree. Multiply the two inequalities in naturals and sum.

Apply budget_eraseThree_le_bitTag with the three empty-bucket
invariants and joinedWord_le_bitLift for the first comparison.
Then apply budget_eraseThree_bitTag_le_maxTag and
joinedWord_bitLift_le_tagless. Compose to obtain the second terminal
premise of retain_walk_sandwich. Set fst to false for completeStage's
continuation. The proof also covers direct starts with fst true.
This addresses the terminal premises independently of the mode
index needed at positive horizons. The price change requires the
separate corrected WalkBill replay.
