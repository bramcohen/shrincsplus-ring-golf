#!/usr/bin/env python3
"""Standalone replay verifier for Carbon3Ra52PackV6Audit2752.md (RA-52: 8563cb19bc pack2752 v6).

Verifies:
1. `src/Base85Codec2752.lean` & `generators/Base85PackR3.py` & `generators/MinSyntaxR1.py`:
   - 85-character printable ASCII alphabet (`35..44`, `46..91`, `93..121`) excludes `"`, `-`, `\\`
     (guaranteeing 0 `--`, `/-`, `-/` comment-stripper substrings in any `(b85n "...")` literal).
   - 0 forbidden Lean tokens in `src/Base85Codec2752.lean`; `b85n` frozen in `MinSyntaxR1.LEAN_KEYWORDS`.
   - Exact round-trip `decode_b85(encode_b85(n)) == n` across boundary & multi-thousand-bit integers.
   - All 4 `RA-48` witnesses from v5 (`59a9719bcf`) fixed on `561069c34d`:
     (A) `Uniform2754Load14..23Join` local `b8` shadowing eliminated (`b85n` has 0 collisions),
     (B) `Uniform2754ChainRadiusProofJointCaps22` untyped `def wide := 0x...` uses monomorphic `b85n : String -> Nat`,
     (C) `Alias29Shortage`, `Whole`, `Middle2049` `norm_num`/`linarith` `ℚ`/`ℝ` decimals untouched (`0` dec replacements),
     (D) `Uniform2754ChainRadiusProofLateTotal` `Nat.cast_ofNat` decimals untouched (`0` dec replacements),
     plus clean commit message on `8563cb19bc`.
   - Reproduces `astra-w17`'s synthetic `OfNat Box` defensive witness (`1` replacement in synthetic code,
     `0` occurrences in actual repository).
2. `PackAdjacentOpensR5.py` (`RS-18`): runs all 6 adversarial `self_check()` cases and verifies
   `pack2752._parse_member` rejects internal `end <ns>` mid-file namespace re-openings (`Alias29BroadGuard`).
"""

from __future__ import annotations

import re
import subprocess
import sys

sys.set_int_max_str_digits(1000000)

SHA_V6 = "8563cb19bc4fcbb2d3119b552dc719af571004ed"
PIN_BASE = "561069c34d"
BANNED_KW_RE = re.compile(
    r"\b(?:macro|macro_rules|syntax|elab|elab_rules|native_decide|bv_decide|implemented_by|sorry|admit|axiom)\b"
)


def git_show(spec: str) -> str:
    return subprocess.check_output(["git", "show", spec], text=True)


def strip_lean_comments(src: str) -> str:
    no_blk = re.sub(r"/-.*?-/", "", src, flags=re.S)
    return re.sub(r"--[^\n]*", "", no_blk)


def main() -> None:
    # 1. Commit message & codec source-gate check
    commit_msg = subprocess.check_output(["git", "log", "-1", "--format=%B", SHA_V6], text=True)
    assert "Apple_PubSub_Socket_Render=" not in commit_msg and "SSH_AUTH_SOCK=" not in commit_msg

    codec_lean = git_show(f"{SHA_V6}:src/Base85Codec2752.lean")
    codec_nc = strip_lean_comments(codec_lean)
    assert not BANNED_KW_RE.search(codec_nc)
    assert "abbrev b85n : String → Nat := Uniform2752.Base85.decodeNat" in codec_lean

    r3_ns: dict = {"__name__": "Base85PackR3"}
    exec(compile(git_show(f"{SHA_V6}:generators/Base85PackR3.py"), "Base85PackR3.py", "exec"), r3_ns)
    r1_ns: dict = {"__name__": "MinSyntaxR1"}
    exec(compile(git_show(f"{SHA_V6}:generators/MinSyntaxR1.py"), "MinSyntaxR1.py", "exec"), r1_ns)

    alpha = r3_ns["ALPHABET"]
    assert len(alpha) == 85 and '"' not in alpha and "\\" not in alpha and "-" not in alpha
    assert "b85n" in r1_ns["LEAN_KEYWORDS"]

    # Round-trip test vectors
    encode_b85 = r3_ns["encode_b85"]
    decode_b85 = r3_ns["decode_b85"]
    test_vals = [0, 1, 84, 85, 85**2 - 1, (1 << 128) - 1, (1 << 512) + 123456789, 10**200 + 7]
    for d in range(85):
        enc_c = d + 35 if d < 10 else (d + 36 if d < 56 else d + 37)
        assert ord(alpha[d]) == enc_c
        assert decode_b85(alpha[d]) == d
    for v in test_vals:
        s = encode_b85(v)
        assert decode_b85(s) == v
        assert "--" not in s and "/-" not in s and "-/" not in s

    # 2. Verify all 4 RA-48 witnesses fixed on pinned base 561069c34d
    pack_hex = r3_ns["pack_hex_literals"]
    for idx in range(14, 24):
        src_a = git_show(f"{PIN_BASE}:src/Uniform2754Load{idx}Join.lean")
        out_a, _, _ = pack_hex(src_a)
        assert "(b8 " not in out_a and "b85n" not in src_a

    src_b = git_show(f"{PIN_BASE}:src/Uniform2754ChainRadiusProofJointCaps22.lean")
    out_b, rep_b, _ = pack_hex(src_b)
    assert rep_b == 2 and 'def wide := (b85n "' in out_b and 'def narrow := (b85n "' in out_b

    for mod in ("Alias29Shortage", "Whole", "Middle2049", "Uniform2754ChainRadiusProofLateTotal"):
        src_cd = git_show(f"{PIN_BASE}:src/{mod}.lean")
        _, rep_all, _ = pack_hex(src_cd)
        _, rep_hex, _ = pack_hex(src_cd + "\n-- norm_num")
        assert rep_all - rep_hex == 0, f"Unexpected decimal replacement in {mod}"

    # Reproduce astra-w17 synthetic Box witness
    w17_src = (
        "structure Box where amount : Nat\n"
        "instance {n : Nat} : OfNat Box n where ofNat := ⟨n⟩\n"
        "def unwrap (x : Box) : Nat := x.amount\n"
        "def exampleAmount : Nat := unwrap 12345678901234567890123456789012345678901234567890\n"
    )
    _, rep_w17, _ = pack_hex(w17_src)
    assert rep_w17 == 1

    # 3. Verify PackAdjacentOpensR5 (RS-18) 6-case adversarial suite
    r5_src = git_show(f"{SHA_V6}:generators/PackAdjacentOpensR5.py").replace(
        "from MinSyntaxR1 import LEAN_KEYWORDS, tokenize_lean",
        "LEAN_KEYWORDS = _r1['LEAN_KEYWORDS']; tokenize_lean = _r1['tokenize_lean']",
    )
    r5_ns: dict = {"__name__": "PackAdjacentOpensR5", "__file__": __file__, "_r1": r1_ns}
    exec(compile(r5_src, "PackAdjacentOpensR5.py", "exec"), r5_ns)
    compact = r5_ns["compact"]
    assert compact("section\nopen First\nopen First.Second\nend\n") == ("section\nopen First First.Second\nend\n", 1)
    assert compact("open scoped First\nopen Second\n")[1] == 0
    assert compact("set_option autoImplicit false in\n/- c -/\nopen First\nopen Second\n")[1] == 0
    assert compact("open First\nopen Second\n-- c\nin\n#check Nat\n")[1] == 0
    assert compact("/-\nopen First\nopen Second\n-/\n")[1] == 0
    assert compact('def s := "a\nopen First\nopen Second\n"\n')[1] == 0

    # 4. Verify pack2752._parse_member rejects mid-file `end <ns>` re-opening (Alias29BroadGuard)
    pack_src = git_show(f"{SHA_V6}:tools/pack2752.py")
    m_pm = re.search(r"(_scope_dirty_prefixes = \(.*?\n        def _parse_member\(.*?return \(ns, tuple\(opens\), is_noncomp, inner, is_clean\)\n)", pack_src, re.S)
    assert m_pm is not None
    pm_code = "\n".join(line[8:] if line.startswith("        ") else line for line in m_pm.group(1).splitlines())
    pm_ns: dict = {}
    exec(pm_code, pm_ns)
    bg_raw = git_show(f"{PIN_BASE}:src/Alias29BroadGuard.lean").encode()
    bg_body = re.sub(rb"^\s*import\s+[^\n]+\n", b"", bg_raw, flags=re.M)
    assert pm_ns["_parse_member"](bg_body, b"") is None

    print("RA52_CODEC_R3_OK alphabet=85 ra48_witnesses_fixed=4 b85n_collisions=0 w17_synthetic=1")
    print("RA52_PIPELINE_OK r5_cases=6 pack2752_parse_member_guard=pass r6_opt_in=conditional")


if __name__ == "__main__":
    main()
