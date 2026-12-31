"""Emit independent proofs for all installed dates. Run at the repository root."""
from hashlib import sha256
from pathlib import Path

src = Path("src")
digest = sha256()
modules = []


def emit(name, text):
    data = text.encode()
    digest.update(name.encode() + b"\n" + data)
    (src / (name + ".lean")).write_bytes(data)
    modules.append(name)


def cases(names):
    return "".join(f"  · exact {name}\n" for name in names)


for k, width in enumerate((16, 32, 64)):
    imports = []
    proofs = []
    for u in range(17):
        q = u + 29
        refs = []
        for t in range(8):
            suffix = f"W{width}Q{q}J{t+36}"
            name = "HeavyCuts" + suffix
            theorem = "HeavyCuts2752." + suffix.lower()
            imports.append(f"import {name}\n")
            refs.append(theorem)
            emit(name, f"""import HeavyCuts2752
set_option maxHeartbeats 4000000
set_option maxRecDepth 32000

theorem {theorem} : HeavyCuts2752.cell {k} {u} {t} := by
  unfold HeavyCuts2752.cell
  decide +kernel

#print axioms {theorem}
""")
        row = f"w{width}q{q}"
        proofs.append(f"""theorem {row} : ∀ t : Fin 8, cell {k} {u} t := by
  intro t
  fin_cases t
{cases(refs)}
#print axioms {row}
""")
    name = f"width{width}"
    proofs.append(f"""theorem {name} : ∀ u : Fin 17, ∀ t : Fin 8, cell {k} u t := by
  intro u
  fin_cases u
{cases([f"w{width}q{q}" for q in range(29, 46)])}
#print axioms {name}
""")
    emit("HeavyCutsWidth" + str(width),
         "".join(imports) + "\nnamespace HeavyCuts2752\n\n" +
         "\n".join(proofs) + "\nend HeavyCuts2752\n")

lake = Path("lakefile.toml")
lines = lake.read_text().splitlines(True)
for name in [*modules, "HeavyCutsInstalled2752"]:
    line = f'  "{name}",\n'
    if line not in lines:
        i = next(i for i, s in enumerate(lines) if s.startswith('  "H') and s > line)
        lines.insert(i, line)
lake.write_text("".join(lines))
print(len(modules), digest.hexdigest())
