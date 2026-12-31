# Replay a successful model suffix

W21.159 transcribes the right model paragraph of NonceUpperAcross2752
on 90b74f20c. In the namespace of SignLogLowerReturnModel2752 let
ReplayWon be ModelRun with the result field replaced by Won l I G t
and the tag parameter replaced by G. The target is

~~~lean
theorem ModelBuild.replayWon {G : Heap} {g : Hash} {c : MachineState}
    (model : ModelBuild x s l y h qs I p)
    (entry : Entry x d w l y u s) (physical : SeekEntry l I s t b)
    (across : Side l c b) (agree : ∀ q ∈ rs, h q = g q)
    (models : ∀ a, AtSeek l I H₀ a → Caller l I a → Side l c a →
      ∃ v, FinishRun l I g H₀ a (some G) rs v) :
    ∃ v, ReplayWon x l y h p I G (qs ++ rs) v
~~~

Use ModelBuild.run with across composed componentwise with the local
side after setup. Apply Issue.replay only to the returned prefix and
trace on rs. Keep the same terminal state, the same budget and the
Won projection. The saved fields still follow from the original frame.
ReplayWon.selected follows ModelRun.selected with this projection.
No upper selection under the new hash is asserted.
