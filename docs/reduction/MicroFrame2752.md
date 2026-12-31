# The common frame before a subword register or memory update

In the Rv namespace of Alias29Rv at 9d3caf2bf use the following
statements. The helper ends before writing the destination. The store
and load therefore have exactly the same frame at this point.

```lean
theorem subRead_sound {cfg : Config} {σ σ₁ σ₂ : SymState} {a key : Addr}
    {w bo : Nat} {v : E} {os : List Oblig}
    (hc : checkValid σ a w = some σ₁) (hk : subKey σ₁ a = (σ₂,key,bo))
    (hr : readMem cfg key σ₂.mem = some (v,os)) (s : MachineState)
    (ho : ∀ o ∈ (σ₂.addObls os).obl, o.holds s) :
    σ.obl ⊆ (σ₂.addObls os).obl ∧ accessValid (a.eval s) w = true ∧
    key.eval s = alignToDword (a.eval s) ∧ bo = byteOffset (a.eval s) ∧
    memEval s σ.mem (alignToDword (a.eval s)) = v.eval s ∧
    σ₂.regs = σ.regs ∧ σ₂.mem = σ.mem

theorem symMicro_sound {cfg : Config} {pc : Word} {σ σ' : SymState} {m : Micro} {ctl : Option E}
    (h : symMicro cfg pc σ m = some (σ', ctl)) (s : MachineState)
    (hobl : ∀ o ∈ σ'.obl, o.holds s) :
    σ.obl ⊆ σ'.obl ∧ m.exec (σ.toState s pc) = some (σ'.toState s (nextPc s pc ctl))
```

Restrict ho to σ₂.obl by addObls_sub and apply subKey_sound. Its
inclusion permits a further restriction to σ₁.obl, giving access
validity and both frame equalities by checkValid_sound. Compose the
three inclusions forwards and both frame equalities backwards.
Every item of os belongs to the final obligations by addObls_mem_obl.
Thus readMem_sound identifies the value read. Rewrite its memory by
the two frame equalities and its address by the aligned key equality.

The final updates preserve the obligation field definitionally. For
a subword load use the read equality and byte offset with read_sub
and mkUn_eval. For a subword store use write_sub, the same read and
offset, then mkBin_eval and memEval_writeMem. In each case the other
state component is preserved by the corresponding frame equality
and addObls_regs or addObls_mem. The full word cases still use the
original address. The two jump cases share the link register value
pc + 4 but retain their distinct target calculations.
