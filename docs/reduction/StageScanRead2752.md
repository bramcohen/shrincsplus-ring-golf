# CERT.3.2.6.C — the installed scan read boundary

Use interpreter fuel in instructions, rather than cycle
charges. At a live cut n, trace_cut_ready gives an
unfinished run and fsAt_scanAt gives the installed scan
state. LogCap.call on that state supplies twelve ordinary
instructions followed by a valid single-block hash at
the scan coordinate. Hence at n+12 the run is still
unfinished, with no added oracle calls. At n+13 the
ordered call list is the one at n followed by that one
coordinate. This statement allows a repeated coordinate:
the issued call is an appended occurrence.

The call-list equality follows from an open-prefix
concatenation lemma for execute. Fix the hash and split
fuel as a+b, where the run of a instructions is open.
The call list through a+b is the list through a
concatenated with the b-instruction call list from the
state after a. Induct on a, generalizing the start
state. At zero the prefix is empty. On an ordinary
instruction, the map adding its cycle charge does not
change the call list, and the prefix openness and state
come from the recursive execution. On a valid hash the
same first coordinate is prepended to both call lists,
and the continuation uses the same reply. The evaluated
charge changes neither the exit nor the state, so
openness is inherited by the recursive prefix. Failed
fetch, rejected instructions and terminal ecalls
contradict openness. This proves exact concatenation
even when the b-instruction continuation terminates.

Apply concatenation with a=n and b=12 or 13. The
ordinary prefix consumes all twelve instructions without
queries. With thirteen instructions, Steps.execute
reduces to one instruction on the valid hash state; the
remaining fuel after the hash is zero and the call list
is the singleton. Evaluated splitting at n, followed by
Steps.execute with zero remaining fuel, proves openness
at n+12. If the run is terminal at CYCLE_LIMIT, it
follows that n+12 < CYCLE_LIMIT: otherwise evaluated
splitting at CYCLE_LIMIT would make the later execution
terminal as well. Thus n+13 is a bounded scan-read
checkpoint on live runs. This is a checkpoint for
StageTraceCyl; the subsequent search-entry first hits
still require their own installed predicates and setup
bounds.
