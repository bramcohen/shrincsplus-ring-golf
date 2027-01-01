# Supplying Calls D before the concrete population (R.2–R.5, R.12)

ReaderWinnerOpening2752 correctly notes that paidFocusedCalls expects
a base and a signing input. Fix hb : Bank.book ⊆ D and an explicit
input : ShrincsGolf.Input legacy2752.sizes .sign. Construct

    paidBase hb input : Calls D
    ht3 := topCyl hb
    ht2 d := paidLayer (0,0,0,d) .ht2
    ht1 s := paidLayer (0,0,s) .ht1
    ht0 b := paidLayer (0,b) .ht0
    ownerExitOne p c v :=
      Owner.first Owner.zeroExit (Owner.extend p (focus E p v))
        (focusedEntry input p c).

Every field has an existing supplier. top_common gives the cylinder
uniqueness used in topCyl, paid_common and paid_separate give the
three paid layers. The owner expression is the body of focusedCalls
after projection and does not read its base. Thus, definitionally,

    paidFocusedCalls (paidBase hb input) input = paidBase hb input.

Among fixed points having ht3 = topCyl hb this one is unique.
Indeed applying paidFocusedCalls discards every field except ht3,
so any two inputs agreeing on ht3 give equal results. This uses no
default or empty success predicate. Apply top_covers to the ht3 field:
a launched run with the specified leaves and agreement on the calls
selects the opposite vector giving its carry modulo 55304. The four
reader facts follow from reader_ft, reader_fs, reader_fb, reader_fo
on this same base and input by the displayed equality.

Use C := paidBase hb input in forwardLeaves D hb C and tagInputs2752
D (fun _ _ => Ut₀ hb C) (fun _ _ => Us₀ hb C) (fun _ _ => Ub₀ hb C)
(fun _ _ => Uo₀ hb C) hb C sel. Both the
bank proof and C are arguments to each row function. The population
construction must scope input before sel and reuse it for offerInputs.
No implication from an arbitrary d.row to a posterior opening follows.
The signing game and salt must still be supplied in the initial row.
