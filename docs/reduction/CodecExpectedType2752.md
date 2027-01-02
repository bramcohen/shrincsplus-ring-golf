# Expected types of numerals in the Base85 packer

The Base85 codec returns a natural number. The byte round trip is
separate from determining whether a source numeral elaborates to that
natural number. Packer v6 at `8563cb19bc` uses the outer result type
of a declaration and a token filter to recognize decimal Nat literals.
That source condition is insufficient.

The following isolated declaration group is a witness. The argument
to `unwrap` has expected type `Box`, so the literal is interpreted
using the declared `OfNat Box n` instance.

```lean
structure Box where
  amount : Nat

instance {n : Nat} : OfNat Box n where
  ofNat := ⟨n⟩

def unwrap (x : Box) : Nat := x.amount

def exampleAmount : Nat :=
  unwrap 12345678901234567890123456789012345678901234567890
```

I ran the exact v6 Python function `pack_hex_literals` on this text.
It changed one numeral and saved 15 characters at that site. The
rewritten body is

```lean
  unwrap (b85n "*33Yl.7QhwXJJ[H.ktVhJu%fW[")
```

Here `b85n` has type `String → Nat` and this group declares no
coercion from Nat to Box. The outer Nat result did not constrain the
expected type of the inner numeral. Position inside a Nat-valued
function or collection similarly does not determine a nested
argument's expected type. This is a source-level witness for the
generic transformation. I did not run Lean locally or measure
whether the merged certificate contains a matching site.

A sufficient replacement condition is that the original site
elaborates to the standard Nat numeral, the decoder identifier
resolves to the intended declaration, and the replacement decodes
definitionally to the same natural. Definitional equality then
permits substitution in every elaborated term context, including
dependent contexts where later expected types mention that numeral.
For source replay the surrounding expression still needs to
elaborate the same way. An explicit typed declaration bank or an
audited site manifest can supply this condition. The checked packed
root, with the same image values and certificate type, is the
acceptance boundary for the production pin.
