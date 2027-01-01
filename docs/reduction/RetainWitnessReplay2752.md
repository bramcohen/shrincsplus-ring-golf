# Replaying the load-six witnesses

The [forward calculation](RetainForward2752.md) groups equal output
states. These four generators print Lean text. The replay manifest
checks the printed bytes and line counts. Kernel checking the generated
declarations is a separate step.

* [RetainStart62752.py](scripts/RetainStart62752.py) with arguments
  `1 1` emits the first transition restricted to total count one.
* [RetainSecond62752.py](scripts/RetainSecond62752.py) expands the
  regular columns of the second transition.
* [RetainFresh62752.py](scripts/RetainFresh62752.py) expands its
  fresh columns using the [cached weights](RetainFresh62752.md).
* [RetainSecondBand62752.py](scripts/RetainSecondBand62752.py) with
  arguments `1 101` combines both contributions for total count one
  and emits 152 grouped states. The rank file name selects degree one
  and the inclusive range from zero to one.
