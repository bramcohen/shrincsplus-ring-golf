# A single installation proof for the joint reset

For integration of W8 a1238fcfea and A5 113930c70 use
SignLogOwnerTreeStart2752.Ready with its A5 high field.
Keep the W8 dispatchInstalled statement and proof in
SignLogOwnerDispatchTree2752. That proof calls the common
install and does not construct Ready. This also supplies the
name required in SignLogCapOwnerStart2752.physical_tight,
ChildNormSeek and ChildSearch. The A5 file at 113930c70
alone does not supply dispatchInstalled.

In the namespace of SignLogCapChildChoiceDispatch2752 the
entire body for the existing dispatchAbove statement can
then be written as follows, with dispatchInstalled in scope.

~~~lean
  obtain ⟨t,run,out,v,e,k,ready,stack,pos⟩ :=
    dispatchInstalled pc base height
  obtain ⟨w,prior,_,link,_,_,mem⟩ := out.tree
  have ra : v.getReg .x1 = h.link :=
    ready.link.symm.trans (prior.link.trans link)
  refine ⟨t,run,out,⟨v,e,stack,ra,pos,ready,k⟩,?_⟩
  intro a ha
  have ne : a ≠ 0x18f8 := by
    rintro rfl
    exact absurd ha (by decide)
  exact (prior.high a ha).trans (mem a ne)
~~~

There are two hidden pre-installation states v and w. Both
link equations refer to t.getMem 0x100000. This is exactly
the equality needed at v to construct Installation. For the
high memory projection use w throughout, since it is w that
comes with the frame to the incoming dispatcher. No equality
of v and w follows from the existential statements or is
needed. In particular do not compose ready.high with mem.

With this choice keep Above and Above.trans from ChildChoiceHeads.
If installedAbove is needed with its original interface, its
body reduces to ready.high. The two proof files ChildChoiceInstall
and ChildChoiceDispatch are 88 and 111 lines respectively on
W8. The projection avoids their duplicated machine executions
in the proof of dispatchAbove. These are source lengths only,
not measured kernel savings. The physical cost, suffix state
and existing time bounds are unchanged.
