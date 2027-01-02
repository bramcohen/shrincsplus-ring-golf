# Keep deck-independent low proof consumers independent

The low-charge composition has two entry points. Its physical part consumes
a proved retained-mass bound and does not mention a guide or a terminal
deck. Its natural-deck wrappers produce that bound from the legacy
numbers. An import of both parts defeats the candidate supplier cut.

Move the first namespace block of LocalFourM1, including interiorSum,
lateSum, lowCharge, deep_le, m1_le_10375 and m1_walk, to a module that
imports PhysicalFour. Each of these declarations has its present
statement and proof. The second block stays in LocalFourM1 as the
compatibility layer with LocalFourNatural. In LocalFourHM1, the uses
of lowCharge and m1_le_10375 belong to the physical block. Its other
supplier Alias29Balance remains. Consequently LocalFourHM1Caps need not
carry the terminal deck solely to prove the inequality on the fixed
late tick cap.

Likewise, expose pairTicks, PairRows, CommonPairRows and the exact
direct sum rule in RetainDeckConsumer. The generic retained bound
proved in RimWarmDeckBoundary2752 belongs in that file. Its proof
uses LocalFourRetained and LocalFourJoint along with RetainLateRates.
The existing RetainAssembly names retainOfCommonBudget and
retainOfCommon continue to instantiate that theorem with the same
naturalChecked and terminal budget. Existing callers can retain their
imports and statements. A replacement low supplier can use the
generic file without accidentally returning the deck proof.

This split keeps the price of the same direct rows, the retained
supplement of 123/1000, the fixed physical charge and the certificate
type. The eventual terminal producer must still supply Due and the
same deck's aggregate payment on the selected route. Any recovered
bytes are conditional on which of the generic imports the actual
closing certificate can use.
