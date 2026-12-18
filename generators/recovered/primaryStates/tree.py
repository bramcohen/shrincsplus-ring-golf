from pathlib import Path
import sys,re
todo=sys.argv[1:]
seen=set()
while todo:
 f=todo.pop()
 if f in seen:continue
 seen.add(f)
 p=Path(f+'.lean')
 if p.exists():
  print(p)
  todo.extend(re.findall(r'^import (\w+)',p.read_text(),re.M))
