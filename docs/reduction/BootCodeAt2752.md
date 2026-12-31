# Combine arithmetic obligations at concrete code sites

In the namespace and scope of CodeAt.of_take in Alias29Reloc, add

    theorem CodeAt.wp {image : Image} {pc : Word} {code : List (BitVec 32)}
        (h : 0x1000 ≤ pc.toNat ∧ pc.toNat % 4 = 0 ∧
          pc.toNat + 4 * code.length < 2 ^ 64)
        (e : (image.code.drop ((pc.toNat - 0x1000) / 4)).take code.length = code) :
        CodeAt image pc code

Apply CodeAt.of_take with h.1, h.2.1, h.2.2 and e. Each occurrence in
the screen already has a fixed expected CodeAt target and three proofs
by decide. Conjunction decision reduces the same three closed tests,
including after a layer split. Preserve the final definitional equality
proof unchanged. The replacement application is CodeAt.wp (by decide) rfl.
This works for distinct image slices without introducing a list equality
decision or unfolding the image to check the three inequalities. Keep the
old lemma for callers with symbolic inputs. Place the helper next to its
supplier so all callers see it through existing dependencies. Charge that
one addition to the incremental signer budget even if located in S.

## Accounting

Run python3 -I -B docs/reduction/scripts/BootCodeAt2752.py on the frozen
SignerBypass2752 directory. Output SHA256
8f45df9703d4f9d28268de2a19106d4f1465ac62bfc6847955a89caa2bfc54d3.
This identifies 226 lines in 111 modules by file digest and line number.
Only exact literal matches in boot survive. Exclude every bypassed and
terminal or residual candidate module, SaveTop and the scan, A5 and range comparisons
listed in the script. Neither CodeAt nor of_take occurs in the name list.
Only subterms change. Bundle boundaries, imports and headers contribute
zero. Reserve another five sites for W22.BC even if already excluded.

Count 47 nonspace bytes against 25 replacement bytes including spaces.
Reserve 600 B for the declaration and print. The paper allowance is
221 × 22 − 600 = 4262 B. If another pass drops a surviving line, remove
22 B per overlap beyond the reserve. Elaboration of the conjunction and
its effect on checking time remain to be measured.

| Parent and key | Stage | Owner | Evidence | ΔμG | ΔB | Δs |
|---|---:|---|---|---:|---:|---:|
| 10.9.1 W17.BCA | 3 | astra-w17 | BootCodeAt2752 combined premises, paper | 0 | −4262 | 0 |
