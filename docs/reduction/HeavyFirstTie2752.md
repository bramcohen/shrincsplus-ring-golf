# Identifying a shared first boundary by a comparison site

Fix the first turn j and a selected first point of age m≤8.
The first point is placed at anchor j, age m+1. Thus any ordinary
point from an earlier anchor is excluded by the older-anchor proof
using only this placement. The only request from anchor j still
present is A, on a different date.

Shift any later ordinary point at this date to j+1. Put L=2^m and
write its unreflected coordinate as L w(j+1)+1024+x with 0≤x≤L.
In the first frame w(j+1) has coordinate 1 at age zero. If the frame
is forward, the ordinary coordinate is congruent to 1024+L+x.
If reversed, the coordinate is 1024+2L−x modulo 2049, using
−1025 ≡ 1024. The selected first coordinate is 1024+z, 0≤z≤L.
Since 2L≤512, equality forces z=L. Thus only the near endpoint
requires further work. It has m≤5.

Construct a comparison site at this point, without selecting it for
the schedule. If the first m+1 oriented target bits are zero, the
target at age m has coordinate L and turns by oriented zero. The
comparison role is A at j+1+m. If the first one is at zero-based
index a≤m, put t=j+1+a. The target at t has coordinate 2^a and
turns by oriented one. The comparison role is D at t if m=a,
O from t if m=a+1, and X from t of age i=m-a-2 otherwise.

For D the complementary bit is oriented zero. For O the physical
point is 2w(t)+1024+2(1-b) modulo 2049, b the physical bit.
For X it is 2^i(4w(t)+3(1-b))+1024+x with x=0 forward and
x=2^i reversed. To check all three formulas set H=2^(m-a).
In the forward frame the desired boundary is H w(t)+1024. In the
reverse frame it is H w(t)+1024+H. Indeed w(t) is congruent to
2^a times the frame origin plus 2^a forward, or 2^a times the
origin minus one reversed. Substitution verifies the two endpoint
formulas including H=1 for D. These comparison sites satisfy
Ledger.Physical even when the endpoint is absent from the menu,
since that predicate only checks the local role geometry.

HeavyEqualDates now forces any actual coincident ordinary request
to have precisely this role. For the first-one case its root t is
free and has no recorded miss request. For the all-zero case the
ordinary A labels are distinct from the near name. With a compulsory
arrival they are other lanes of the same block embedding. With an
immediate exit the near helper does not arrive. This establishes
the needed separation without enumerating the target words.
