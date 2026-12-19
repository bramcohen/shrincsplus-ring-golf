#!/usr/bin/env python3
"""Reprice the incomplete interior charge with some suffix cuts removed.

    price_variant.py SCRATCH OUT.csv CUTS        (run from the directory of the private sources)

Executes pack_join_incomp.py (not in this repository) on the scratch directory produced by
pack_join_incomp.sh, with the list of cuts (28,32,36,40,44 in the source) replaced by CUTS, for
example 36,40,44. To price another suffix fold, point SCRATCH at a copy of the scratch directory
whose data28_32.bin and data28_28.bin are outputs of fold_pilot.py. With all five cuts and the
original scratch the output equals the archived pack_join_incomp.csv in numerator and bits.
Needs numpy. Numerical estimates only.
"""
import sys
sys.path.insert(0,'.')
from pathlib import Path
scratch,out,cuts=sys.argv[1:4]
src=Path('pack_join_incomp.py').read_text()
old="for b in (28,32,36,40,44):"
assert src.count(old)==1
src=src.replace(old,"for b in (%s,):"%cuts)
# The earlier prices are read only to print a comparison; their CSVs are not archived.
a="for src,col in [('multi_deep_djoin','charge'),('wings_tail','incomplete')]:";b="if first==1:prior={k:F(0) for k in raw}"
assert src.count(a)==1 and src.count(b)==1
src=src.replace(a,"for src,col in []:").replace(b,"prior={k:F(0) for k in raw}")
import types
# stage_probe imports joined_gap only for a function that the phase bounds do not use; its own
# imports read intermediate files that are not archived.
sys.modules['joined_gap']=types.SimpleNamespace(early=None)
sys.argv=['pack_join_incomp.py',scratch,out]
exec(compile(src,'pack_join_incomp.py','exec'),{'__name__':'__main__'})
