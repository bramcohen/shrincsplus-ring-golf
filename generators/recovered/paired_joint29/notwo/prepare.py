__file__="pack_join_shallow.py"
"""Prepare Uniform12 inputs for the 11-word paired comparison. Use a private temporary directory."""
from pathlib import Path
import os,sys
path=Path(sys.argv[1]).resolve()
path.mkdir(exist_ok=True,parents=True)
src=Path('/tmp/paired_joint29/notwo/d03_inner.py').read_text().split(' exec("(out/')[0]
src=src.replace('with tempfile.TemporaryDirectory() as tmp:','tmp=str(path)\nif True:')
exec(Path('wings_inner.py').read_text().split('runpy.run_path')[0])
exec(src)
(path/'model.cpp').write_text(s)
