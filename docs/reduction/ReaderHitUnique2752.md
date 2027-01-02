# Unique successful lower callback from a fixed machine state

W21.155 transcribes NonceLowerCallback2752 on a2ae9f0ee.
Inside SignerLog.Scan.PathWindow take

~~~lean
def HitAt (h : Hash) (l : Layer) (s t : MachineState) (i : ℕ) : Prop :=
  Prefix image h (stop l) s t i ∧ t.pc = resultPC l ∧ t.getReg .x10 = 1 ∧
    ∃ r k a, Inputs l r k a t

theorem hit_unique {h : Hash} {l : Layer} {s t v : MachineState} {i j : ℕ}
    (a : HitAt h l s t i) (b : HitAt h l s v j) : i = j ∧ t = v
~~~

Keep the first two ordinary prefixes from selected_both at fuel
one and two. Their PCs are callPC plus 8 and 16. At fuel at least
three the three-step prefix leaves the path entry with the remaining
fuel. Apply to_reveal_framed with the supplied Inputs.

For the resulting run from Inside to successPC use the induction of
before_reveal. At refl, Endpoint.observe_eq fixes the state. At step
a reveal-window start would put the end inside interior by advance
and remain, contradicting avoid. In the other case the PC is in
windows at zero fuel. At positive fuel compose Prefix.ordinary with
the induction hypothesis at one less fuel. The layer cases exclude
resultPC in the windows, at successPC and at both short prefixes.
This proves hit_departed at every positive residual fuel.

Evaluate both starts at the larger length. If different, one result
is at resultPC by the zero-residual prefix and the other is away
from it by hit_departed. At equal lengths both residuals are zero
and the observed states coincide. The statement is for a fixed
hash and a fixed initial state within one physical run.
