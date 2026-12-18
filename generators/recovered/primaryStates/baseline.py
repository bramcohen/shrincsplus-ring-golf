from Uniform2754ChainPrefixProofReusablePilot import *
body='open Bank5.Unit\ndef table : Deck := fun e l i o t =>\n'
for e,l in pairs: body+=f'  if e={e} ∧ l={l} then cell{e}x{l} i o t else\n'
body+='  sourceDeck 28 16 8 e l i o t\n\ntheorem checked : Agrees table 28 16 8 := by\n  intro e l h\n  unfold table\n'
for e,l in pairs:
    body+=f'  by_cases c : e={e} ∧ l={l}\n  · obtain ⟨rfl,rfl⟩ := c;exact cell{e}x{l}OK\n  simp only [c,if_false]\n'
body+='  exact sourceOK 28 16 8 e l h\n#print axioms checked\n'
emit('PilotBefore',imports,body,'PilotBefore')
