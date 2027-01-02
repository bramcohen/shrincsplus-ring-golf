"""Stress both sides of folded allowances at q=28 on all three widths."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path('docs/reduction/scripts').resolve()))
from JointHistoryPilot2752 import C, pilot

for ix, e in [(918,28),(1046,28),(968,4),(945,2),(995,28),(1019,28)]:
    pilot(C.selected()[ix,e])
