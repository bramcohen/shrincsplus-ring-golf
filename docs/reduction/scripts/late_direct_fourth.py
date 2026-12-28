"""Emit the fourth terminal family with separate checks for each input and degree."""

import sys


def generate(first, end):
    if (first, end) not in ((0, 5), (5, 9)):
        raise ValueError("Expected one of the two fourth-family ranges")
    lines = [
        "import LateDirectTables",
        "import LateDirectTermRows",
        "",
        "namespace Uniform2754.LateProduct.Fast.Bank.TermRows",
        "set_option maxRecDepth 65000",
        "set_option maxHeartbeats 300000000",
        "set_option Elab.async false",
        "",
    ]
    for d in range(first, end):
        for bit in ("false", "true"):
            lines.extend([
                f"theorem fourth_{d}_{bit} :",
                f"    test detailTable poolTable last 3 {bit} {d} = true := by decide +kernel",
                "",
            ])
    lines.append("end Uniform2754.LateProduct.Fast.Bank.TermRows")
    return "\n".join(lines)


if __name__ == "__main__":
    print(generate(int(sys.argv[1]), int(sys.argv[2])))
