# Track forward writes throughout the low series

W21.169 transcribes NonceLowMarks2752 at 16c8781e5 and the audit
ReaderLowAudit2752 at aafacfc8e. Use Follows and PaintedAt as stated
there. The added Series field is

~~~lean
  paint : PaintedAt h s t b n j
~~~

At zero, the target degree is zero. The hit part of Turn.read gives
the initial registers. At a successor the hit at n+1 remains untouched
by the tail: tag_unique and fit would otherwise put a smaller degree
at the same serial. Use offCell and Turn.read. For k at most n, use
tail.paint with the same X. LinkRead.step, the first call's header,
tagDown and the current register and radix equations give X n by
Follows at n. For every earlier step, LinkRead.reset makes the
new radix 131, equal to the old radix strictly below n+1. Use
target.move to pass the hit to the tail. This strengthens the
constructed Series inside the existing column log, so the caller
retains exactly the same path.
