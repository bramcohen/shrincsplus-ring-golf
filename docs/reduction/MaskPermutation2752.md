# From replacement counts to the full column law

This is the counting version of [NonceCylinder2752](NonceCylinder2752.md).
Use the Sampling namespace and opens of SignLogInstalledGridColumn2752.
Pool auxiliary tags before checking stability. Extend the live mask by
the empty set outside eligibility. Its stratum needs no hypothesis in
practice since overlay leaves the physical column unchanged there.

~~~lean
variable {E I V C : Type} [Fintype E] [Fintype I] [Fintype V]

def StableCounts (coin : E → C) (A : E → I → Prop) (H : E → I → V) :=
  ∀ c m h z, Fintype.card {e // (coin e,A e,H e) = (c,m,h)} ≤
    Fintype.card {e // (coin e,A e,H e) = (c,m,overlay m h z)}

theorem overlay_count (coin : E → C) (A : E → I → Prop) (H : E → I → V)
    (stable : StableCounts coin A H) (c : C) (y : I → V) :
    Fintype.card {w : E × (I → V) //
      (coin w.1,overlay (A w.1) (H w.1) w.2) = (c,y)} =
      Fintype.card {e // (coin e,H e) = (c,y)} * Fintype.card (I → V)

def ColumnLaw.ofStable {K : Type} {live : E → Prop} {D : Finset Query}
    (P : Template K V live) (coin : E → Coins) (orig : E → Half → Half → Tables D)
    (A : Half → Half → E → D → Prop) (H : Half → Half → E → Tables D)
    (masks : ∀ i j (u : {e // live e}), A i j u.val = P.mask i j D u)
    (fixed : ∀ i j (u : {e // live e}), compatible (A i j u.val)
      (H i j u.val) (P.fixedTable i j D u))
    (stable : ∀ i j, StableCounts coin (A i j) (H i j))
    (joint : ∀ i j c (y : Tables D),
      Fintype.card {e // (coin e,H i j e) = (c,y)} =
      Fintype.card {e // (coin e,orig e i j) = (c,y)}) :
    ColumnLaw P coin orig
~~~

Fix an input ticket e and independent table z. Its key is (c,m,h,z),
where the first three components are its coin, mask and physical table.
For every key choose once an injection from the ticket fibre at (c,m,h)
to the one at (c,m,overlay m h z), using StableCounts. Map the pair to
the injected ticket and the complementary table overlay m z h.

The output key recovers the input key by the same swap. At each address
either both words stay or the two are exchanged. Thus equal outputs
force equal keys, including the replacement table, and then the very
same injection was used on both inputs. Its injectivity recovers e.
This finite self injection is a permutation. Restrict it to the requested
coin and sampled column. The image consists exactly of the physical
fibre times all tables, proving overlay_count even for empty fibres.
There is no claim that applying the ticket injection twice returns e.

Use overlay of H as the sampler. On live tickets masks identifies the
free cells and fixed supplies every other word. Apply overlay_count,
then joint, for its law. ColumnLaw.room now applies for any replica
parameter. Both physical premises remain to be supplied. In particular
uniformity alone cannot supply stability. On two equiprobable one-bit
tables at a constant coin, free the bit only on input zero. The two
independent replacement choices yield just one zero in four pairs.
