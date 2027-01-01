# Identify the common heap at two actual callback states

W21.157 transcribes NonceLowerCallback2752 and the one-layer part
of NonceUpperAcross2752 on 555d8d848. For two Payment.Search
witnesses from the receipt calls at layer l, assume their Launch,
equal place, both status registers one, both CoeffAt and Scheduled
at r,H, and agreement on SearchPublic. Take equality of the two
launch target words and equality of the incoming input numbers.
The output for the actual search terminals t and b is

~~~lean
∃ (I : Inputs) (G : Heap), Won l I G t ∧ Won l I G b
~~~

Use callbackDigit and callbackUpper with reflexive Preserved to
get CallSide's first two fields by equality of place. At ht2 use
priorTo to reduce both target words to the launch targets. At
the other layers readTarget is the incoming input by Entry.target.
Pad and cursor are in req. Apply Search.commonInputs and setupSeek
separately on each physical side. The left tree index follows from
Shared, Builder.tree and Entry.physicalTree. Apply togetherPublic
at the left with callbackAllowed and callbackPublic after the
frame of setup. On a none result, run the left base ModelBuild.
Its prefix leaves at least 7000 steps. Apply base_zero with four
steps and contradict flag via Search.tag. In the some G case
retain Won on the left and apply the continuation at the right
seek with CallSide.atSeek. It returns a second Won for I,G.
Under the right hash replay only this last prefix via Issue.replay
using the public list. Each builder and setup keeps its own hash.

For either side concatenate builder, setup and final prefix. A Won
at the constructed state gives Picked by Won.shared with itself.
Move the saved input along the combined frame, take the cursor
at 0x1908 and apply Picked.inputs. This yields HitAt. The original
Search has HitAt by its own path, report and selected pairs as in
Search.passTrace. Apply hit_unique separately on each side. No
claim of agreement between arbitrary archives is needed.
