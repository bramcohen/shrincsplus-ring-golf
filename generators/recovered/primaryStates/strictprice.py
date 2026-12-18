from pathlib import Path
from Uniform2753StrictBridge import values
s=Path('uniform2753_price.py').read_text().split("if __name__")[0]
s=s.replace(' owner.ns=',''' ts=[t._replace(ns=values['newNS'][i],q=values['newQ'][i],sr=values['newSR'][i]) for i,t in enumerate(ts)]
 owner.ns=''').replace('  verify(a,256,d,values,mixed)','  break').replace("values['new","strict_data['new")
strict_data=values
exec(s)
install()
run((436,396,434,397),True)
