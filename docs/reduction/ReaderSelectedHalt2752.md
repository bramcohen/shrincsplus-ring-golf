# Transport a selected callback to the unique halt

In the namespace of SignLogCapBridge2752 the final obligation can use
the actual selected callback returned by Launch.ownerSelected.

```lean
theorem selectedHalt {z u T : MachineState} {h : Hash} {m : Message}
    {pk : PublicKey} {n : ℕ} (run : Arrived u h T)
    (halt : Issued.Halt SignerLog.History.im T)
    (hit : ∃ v, Arrived u h v ∧ SelectedAt z h m pk n v) :
    HaltResult z h m pk n T
```

Choose v from hit. Apply Arrived.peel to the path to v, the path to T
and the halt at T. This gives a path from v to T. Apply selected_path
to the selected witness and this suffix. Its postcondition implies a
halt by the first projection of HaltResult. Arrived.halt_post with
the same suffix therefore gives HaltResult at T.

In chargedHalt the selected branch can take the existential conclusion
above at n = 2^25 − (i+1), rewrite that index by idx, and return the
second projection. This avoids identifying the selected state v with
the independently produced search endpoint Y. The implication still
requires the paid bank provenance and a successful owner outcome in
order to apply Launch.ownerSelected. The argument here only transfers
an existing successful witness.
