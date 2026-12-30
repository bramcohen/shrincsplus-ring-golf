"""Emit a local Lean probe for one exact ordinary group at load six."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from RetainExactSix2752 import walk
from RetainForward2752 import digits, refined


def main():
    states = next(states for b, _, _, _, states in walk(16) if b == 3)
    weights = {(z, tz): m for (k, x, y, z, tx, ty, tz, i), m in states
               if (k, x, y, tx, ty, i) == (0, 1, 0, 0, 0, 1)}
    assert len(weights) == 19
    coeff = [0] * 36
    for (z, tz), m in weights.items():
        word = refined(16, 4, 5, 0, z, 0, tz, 6)
        for e, l, d in digits(word, 5, 6, 96):
            coeff[e+7*l] += d*m
    bits = sum(coeff).bit_length()
    expected = sum(x << (bits*j) for j, x in enumerate(coeff))
    assert expected.bit_length() < 36000
    print("import RetainOrdinaryShift2752\n")
    print("namespace RetainPacked2752.OrdinaryGate.Sample")
    print("def v : State := ⟨0,1,0,0,0,0,0⟩")
    print("def weights : Weights")
    for (z, t), m in sorted(weights.items()):
        print(f"  | {z}, {t} => {m}")
    print("  | _, _ => 0")
    print("def bits := (shiftWord v weights 16 4 6 0).log2 + 1")
    print(f"theorem width_eq : bits = {bits} := by decide +kernel")
    print(f"theorem word_eq : shiftWord v weights 16 4 6 bits = {expected:#x} := by decide +kernel")
    print("end RetainPacked2752.OrdinaryGate.Sample")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
