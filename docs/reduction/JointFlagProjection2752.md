# Reading compressed flags (staging)

The ledger sees f at arrivals, but finish stores 2*(f/2)+1.
At the guard the live flags are 0 and 4 and finish stores 3
and 7. In each case the site price is unchanged, even with
arbitrary vector data.

For any used lag n≥9 at date s, the row is zero if n>s.
Otherwise put t=s−n and b=s/4. We have b−t/4≥2 since even
the largest difference across adjacent blocks is seven.
At s=44 the bound improves to three because t≤35. Thus every
take test that consults a bit reads bit one or two (guard
only bit two). If f/2=g/2 resp. f/4=g/4 these bits coincide.
The equality holds termwise in incoming, hence in site without
any monotonicity or positivity requirement. The compressed
arrival index is ⟨f/2,_⟩ : Fin 4, and the compressed terminal
index is ⟨f/4,_⟩ : Fin 2. Apply Cert.arrival and Cert.terminal
after rewriting the flags. This covers guard and all 44 arrival
dates. For first markers use the full uncompressed flag and
Cert.front, with s < cut iff s ≤ 4*(I.j/4)+10.
