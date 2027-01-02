# Keeping the ordered queries through marked leaf rounds

Work first on the zero-link signer in LowerLeaf. Record the exact hash
input in the execution relation. There is no need to extract data from an
Exact proof by elimination into Type.

```lean
inductive AskedRun (h : Hash) : MachineState → MachineState → ℕ → List Query → Prop where
  | steps {s t i c} (r : Steps Signer.image s i c t) : AskedRun h s t i []
  | hash {s : MachineState} (op : fetch Signer.image s = some (.base .ECALL))
      (mode : s.getReg .x5 = 0) (valid : hashArgumentsValid s = true) :
      AskedRun h s (writeHash s (h (hashInput s))) 1 [hashInput s]
  | trans {s t u i j xs ys} (a : AskedRun h s t i xs) (b : AskedRun h t u j ys) :
      AskedRun h s u (i+j) (xs ++ ys)

theorem turn_queries {f1 f2 : Word} {k : Nat} {s1 s2 t1 t2 : MachineState}
    (e1 : AtMark l s1 f1 d k) (e2 : AtMark l s2 f2 d k) (hd : d < chains l) (hk : k < rounds l)
    (q1 : Turn l h f1 d k s1 t1) (q2 : Turn l h f2 d k s2 t2) (A : MAgree d s1 s2) :
    MAgree d t1 t2 ∧ t1.getReg .x30 = s1.getReg .x30 ∧
    ∃ w : MachineState, w.getReg .x30 = s1.getReg .x30 ∧
      AskedRun h s1 t1 (roundSteps l f1 d k) [mkQuery 1 le_rfl (LeafMark.packet w)] ∧
      AskedRun h s2 t2 (roundSteps l f2 d k) [mkQuery 1 le_rfl (LeafMark.packet w)]
```

In turn_spec retain the three pieces of the rerun through the header,
ECALL, and answer. Rewrite the input in the list by the header equation
after constructing the run. The same det proof identifies the endpoint.
In turn_agree the equality query_eq pk already holds before comparing
answers. Transport the second list along that equality. Retain wrappers
with the original types so downstream callers do not change.

For any address a write AllowedRun a h s t i qs for AskedRun together
with permission for each element. For two ViaMarks runs at the same d,k,
assume MAgree, d < chains l, and x30.toNat % 4096 = 0 on the left.
Conclude final MAgree and existence of a common qs and lengths i,j with
AllowedRun on both sides. At the end both runs are empty. Otherwise
peel the second run, apply turn_queries, and recurse with the unchanged
x30. Word zero of the common singleton has the low twelve bits of x30,
since the other fields start at bits 33 and 40. This proves chain_permitted.
At the first mark PacketExit.hdr establishes the same low-bit condition
by shifts 16 and 28 and the layer multiple of 4096. Sum lengths separately.

For any r, AskedRun h s t i qs and Leaf.Invariant l s imply Leaf.Invariant l t,
Prefix image h (stop l) (relink r s) (relink r t) i and TracePrefix with
the same states, length and qs. Induct on AskedRun. Use ordinary_prefix
on ordinary blocks and Invariant.hash at ECALL. Its input equality
preserves the original singleton. Concatenation is associative.
