from pathlib import Path
p=Path("Uniform2753Front.lean")
s=p.read_text()
a=Path("Uniform2754ChainFootprintSplitSuggest.lean").read_text()
a=a[a.index("def probe"):a.index("\nend Short")]
a=a.replace("def probe (b ","def probe (u b ").replace("def compute (b ","def compute (u b ").replace("def candidate (N b ","def candidate (N u b ").replace("probe b e","probe u b e").replace("compute b e","compute u b e")
a=a.replace('  if e<h || l<j then','''  let s := PairLite.starts u b
  if e<h || l<j || (s>0 && i) || (s>1 && a) || (s>2 && c) || (s>3 && r) ||
      (s≥2 && e>0) || (s≥4 && l>0) then''')
for idx,(flag,var) in enumerate(zip('iacr','ABCD')):
 a=a.replace(f'reserve {flag} false b {var}',f'reserve {flag} (decide ({idx}<s)) b {var}')
a=a.replace('(A+B)^(e-h) * (C+D)^(l-j)','''(PairLite.factorAt (decide (0<s)) A + PairLite.factorAt (decide (1<s)) B)^(e-h) *
      (PairLite.factorAt (decide (2<s)) C + PairLite.factorAt (decide (3<s)) D)^(l-j)''')
a='namespace Start\nopen _root_.Alias29\n'+a+'''
def propose (N u b : ℕ) : List (Line × Line) :=
  (List.range (N+1)).flatMap fun d => (List.range (d+1)).map fun e =>
    (candidate N u b e (d-e) false,candidate N u b e (d-e) true)
end Start
'''
s=s.replace("def front0",a+"\ndef front0").replace("eval% propose 7","eval% Start.propose 7 16")
p.write_text(s)
