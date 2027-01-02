# Refreshing positions in a list (6.2.2.13)

Let X,Y be finite types with Y inhabited and f : X → Y → Atom.
For a list xs of distinct names let L(xs,F) be the average over
z : X → Y of F applied to the right fold of f x (z x), with unit
(15,0,1). Then

    L([],F) = F (15,0,1)
    L(x::xs,F) = avg y, L(xs, fun a => F (combine (f x y) a)).

Indeed introduce a dummy independent y, and exchange y with z x
by the involution (y,z) ↦ (z x,update z x y). Under this exchange
the head sees y and the tail is unchanged since x is absent.
Average invariance under a finite equivalence proves the step
without choosing a complement enumeration.

Thus L is the right-nested composition pairObs with the single
name functionals P x F = avg y, F (f x y). For the physical
application Y = Digit b × Fin 16. Combining the two independent
functions on X into a function of pairs is an equivalence. For
fixed target t the single name functional is digitObs b t (birth x)
by avg_prod. This is the unrestricted observation after disjoint
run indicators have been summed. The lemma makes no claim that
one fixed physical history alone exhausts the unrestricted law.
