# Independent terminal tariff samples at 2,752

For q=6 take d=0 and mask 1, with s=p=y=0. The only contributing
rank is j=0. The ungrouped test uses b=6, h=0, D=4 and no due bits.
The grouped test uses b=4, h=2, D=3 and one due bit. Both are positive
and exercise the final grid ceiling.

To reproduce the integer targets, evaluate the inner tariff of
Uniform2754WorkerThreeWalkFees.terminal_fees(6) at
(0,0,1,0,0,0,0,0,4) and (1,0,1,2,0,0,0,2,3). Its fourth argument
is 6-b. It computes rank prices by the independent histogram, joins
the sparse menus, and rounds up at the original grid. The corresponding
kernel statements use the project tickets and the six-row ledger.
These two samples check the evaluator only, without imposing either
number as a hypothesis on the full bound.
