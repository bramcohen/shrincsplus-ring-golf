from zipfile import ZipFile
from lxml import etree as ET
from pathlib import Path
import openpyxl, shutil
p=Path('/tmp/chain2754wb')
ns='{http://schemas.openxmlformats.org/spreadsheetml/2006/main}'
with ZipFile(p/'after.xlsx') as src,ZipFile(p/'final.xlsx','w') as dst:
 for item in src.infolist():
  data=src.read(item)
  if item.filename=='xl/workbook.xml':
   root=ET.fromstring(data)
   el=root.find(ns+'bookViews')
   if el is None:
    el=ET.Element(ns+'bookViews')
    root.insert(root.index(root.find(ns+'sheets')),el)
   if not len(el): ET.SubElement(el,ns+'workbookView')
   el[0].set('activeTab','0')
   sheets=root.find(ns+'sheets')
   assert [a.get('name') for a in sheets]==['Uniform2754','Current','Overview']
   sheets.insert(0,sheets[2])
   sheets[1].set('state','hidden')
   sheets.insert(1,sheets[2])
   for name in root.findall('.//'+ns+'definedName'):
    if 'localSheetId' in name.attrib:name.set('localSheetId',str(2-int(name.get('localSheetId'))))
   data=ET.tostring(root)
  if item.filename in ('xl/worksheets/sheet1.xml','xl/worksheets/sheet2.xml','xl/worksheets/sheet3.xml'):
   root=ET.fromstring(data)
   z=root.find(ns+'sheetViews')
   if z is None:
    z=ET.Element(ns+'sheetViews')
    root.insert(0,z)
   if not len(z): ET.SubElement(z,ns+'sheetView',workbookViewId='0')
   z[0].set('tabSelected','1' if 'sheet3' in item.filename else '0')
   data=ET.tostring(root)
  dst.writestr(item,data)
w=openpyxl.load_workbook(p/'final.xlsx',data_only=True)
import json
total,actual=json.load(open(p/'target.json'))
expect=6237.8397285-3354/1048576-1011.982-(5644.489676871868-1011.982-946.931)-total/1000
import math
prices=json.load(open(p/'terminal.json'))
q3=json.load(open(p/'q3.json'))
if q3[-1]:
 assert all(r[2] for r in q3[:-1])
 prices[0][4]=sum(r[1] for r in q3[:-1])
 assert abs(w['Current']['D210'].value-prices[0][4])<1e-12
 assert abs(w['Current']['F60'].value-prices[0][4])<1e-12
 expectedLeft=4.114198599-(prices[0][4]-round(prices[0][3],9))
 if json.load(open(p/'q4.json')): expectedLeft-=0.054626071-round(prices[1][4],9)
 if json.load(open(p/'q5.json')): expectedLeft-=0.976935797-round(prices[2][4],9)
 assert abs(w['Current']['E212'].value-expectedLeft)<1e-12
if json.load(open(p/'q4.json')):
 prices[1][4]=0.054626071
 assert abs(w['Current']['F61'].value-prices[1][4])<1e-12
if json.load(open(p/'q5.json')):
 prices[2][4]=0.976935797
 assert abs(w['Current']['F62'].value-prices[2][4])<1e-12
for i,(label,count,required,scope) in enumerate(json.load(open(p/'pilot.json')),349):
 assert [w['Current'].cell(i,j).value for j in (2,3,4)]==[label,count,required],(i,label)
for i,(label,count,required,scope) in enumerate(json.load(open(p/'links.json')),381):
 assert [w['Current'].cell(i,j).value for j in (2,3,4)]==[label,count,required],(i,label)
for j,row in enumerate(json.load(open(p/'gridforecast.json')),475):
 for col,num in enumerate(row,3):
  assert abs(w['Current'].cell(j,col).value-num)<1e-8,(j,col,num)
side=json.load(open(p/'sides.json'))
for j,row in enumerate(side,484):
 for col,num in enumerate(row,2):
  y=w['Current'].cell(j,col).value
  assert y is None if num is None else math.isclose(y,num,rel_tol=1e-12),(j,col,num,y)
assert abs(w['Current']['D512'].value-1.81303503966163)<1e-12
for j,(key,res,used,room) in enumerate(json.load(open(p/'merged.json')),518):
 assert abs(w['Current']['E'+str(j)].value-room)<1e-8
 assert abs(w['Current']['D'+str(j)].value-used)<1e-8
due=max(117.578906,math.ceil((sum(row[4] for row in prices)+0.806030863634681+0.000314)*1e6)/1e6)
assert abs(w['Current']['G17'].value-due)<1e-9
expect+=117.578906-due
assert w['Current'].title=='Current' and abs(w['Current']['C5'].value-expect)<1e-8
assert w['Current']['E25'].value==len(actual)
for q,v in actual.items():
 assert abs(w['Current']['G'+str(int(q)+25)].value-v/1e9)<1e-9
assert w['Current']['E5'].value==2 and w['Current']['G5'].value==10
for s in w:
 for row in s:
  assert all(c.data_type!='e' for c in row)
orig=openpyxl.load_workbook(p/'before.xlsx').active
new=openpyxl.load_workbook(p/'final.xlsx').worksheets[2]
diff=[c.coordinate for row in orig for c in row if c.value!=new[c.coordinate].value]
print(diff)
assert set(diff)<=set(['B2','B3'])
prices66=json.load(open(p/'late66.json'))
assert len(prices66)==66
for row,(q,u,forecast,actual) in enumerate(prices66,402):
 used=forecast if actual is None else actual
 assert [w['Current'].cell(row,j).value for j in range(2,8)]==[q,u,forecast,actual,used,used-forecast],row
assert w['Current']['F470'].value==691106790 and w['Current']['G468'].value==0
assert abs(w['Current']['F471'].value-179102494/2**20)<1e-8
assert w.active.title=='Overview'
for c,v in zip('BCDEFG',['C5','G21','G22','E5','G5','F21']):
 assert w.active[c+'7'].value==w['Current'][v].value,(c,v)
assert w.active['B7'].value>0
out=Path('outputs/uniform12-01a26d57')
shutil.copyfile(p/'final.xlsx',out/'Uniform2754.xlsx')
shutil.copyfile(p/'after.png',out/'Uniform2754.png')

