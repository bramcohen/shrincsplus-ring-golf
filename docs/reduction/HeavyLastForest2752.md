# Scope of the far endpoint restriction

The preliminary Tips.Retains condition at e79df9788 was too strong.
It required every age-zero coordinate to be far. For example t=42,
P_t=0, b=true and x=1 give a valid tip at 1025 at date 44,
whereas the far coordinate is zero. Height two can select both
endpoints. Only impose the condition at date 45. At age zero that
forces t=43, exactly the height-one case.

For slot 43 use the unreflected frame at the outer child and select
the endpoint (!b).toNat in the height-one forest. This family consists
of the singleton containing just that marker. Expand both child steps
modulo 2049. The outer child is 4P_t+3(!b).toNat modulo 2049. Hence
a represented marker has position 4P_t+3(!b).toNat+1024+(!b).toNat
modulo 2049. Comparing with any lifted physical Tip at that date
forces x=(!b).toNat since both coordinates belong to [0,1].

For a nonzero ordinary choice every selected site at slot 43 is either
the D or O singleton, or belongs to an image of this forest. Only
the third alternative can be a marker. In a successful collection
a marker owned by slot 43 occurs in an ordinary choice for that
slot, since the first slot is earlier. Thus the date-45 restriction
holds for every requested root site. The sinks have no root, so
the implication for them holds as well.
