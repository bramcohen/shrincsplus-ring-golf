# A complete run through one opposite bucket

At the first scan fix the current label, side and child pointers. For
a nonempty bucket a scan emits the packed pair with its first partner.
If the callback resumes, the retained suffix and the reload reestablish
the same conditions for the next scan. This gives a sweep with no
assumption about how to execute a second scan.

The endpoint at an empty list is still before the empty scan. A
reachability relation records all completed callback transitions up
to that point. Thus the caller may use any invariant proved by
induction on those transitions when advancing to the next draw.
For the owner the caller also has to supply the selection condition
at each reachable emission. After reserving the initial approach, each
partner costs at most 38 traversal instructions, including its next
reload. Reaching a credit cut needs no additional execution.

The check models truncation and the remaining traversal budget for
each bucket length through 256.
