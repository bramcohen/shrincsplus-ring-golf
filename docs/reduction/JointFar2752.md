# The actual last slot uses the far endpoint

In Contacts.Cover take an ordinary bookSlot with reverse false. Its
frame is outer w t with forward orientation and its side is 1-d where
d is the target bit at 43. For p a tape and w a target path the claim is

    forestAway (p : Tapes H) (w : Path) (t : ℕ) (lo : 36 ≤ t) (hi : t < 44)
        {A : EndTree.Term} (inF : A ∈ EndTree.forest (44-t) (1-(w.dir 43).toNat))
        {m : EndTree.Mark} (inA : m ∈ A) (l : H)
        (day : t+2+m.1 = 45)
        (hit : (FrameOf.mk (outer w t) false).marker p (t+2) m.1 m.2 l) :
      ¬ Near.Forbidden ((p.pos l 44).val - ((w.site 44).val : ℤ))

For t from 36 through 42 put g = t-35. The marker gives an Entry at
depth 8-g by marker_entry, since its coordinate is between zero and
2^(8-g). The entering edge is from p.pos l 44. A forbidden difference
would force g = 8 by sep45, a contradiction.

At 43 the height-one forest is exactly the singleton term with marker
(0,1-d). Let X be the target position at 44. The sibling has coordinate
X+1-2d and the outer root 2X+3-5d modulo 2049. The selected position is
therefore 2X+1028-6d. If the parent differs by a and the helper bit
is b, this forces 2a+b = 1028-6d modulo 2049. For d=0 the two possible
parent offsets are 514 and -511. For d=1 they are 511 and -514.
All four avoid the entire forbidden set. The near endpoint would fail,
for example d=0 and b=1 give a=513.

In particular all support offsets are forbidden, so a terminal column
at a center or guard helper cannot supply any selected marker on day
45. Requiring a forward frame here is essential. For the actual placement,
both branches of shared are updates of plain preserving reverse, and
the fallback is plain as well.
