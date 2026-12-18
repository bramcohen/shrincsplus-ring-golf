from pathlib import Path
p=Path('Uniform2753ShareFive.lean')
s=p.read_text()
header=s[:s.index('theorem runShared')]
t=header.replace('import Uniform2753SameLateStep','import Uniform2754ChainPrefixProofCrowd')
for batch in [False,True]:
 name='batchedRun' if batch else 'runSheet'
 pad='12 ' if batch else ''
 fn=('spare (' if batch else '')+'nextSheet v j n bits (B j) D (boosted T)'+(') 12' if batch else '')
 t+=f"""
theorem {name}Congr (a : Fin 11) (u v n bits : ℕ) (A B : ℕ → Deck) (C D : Switches) (S : Sheet)
    (h : ∀ j, 5 ≤ j → j < 11 → ∀ T, nextSheet u j n bits (A j) C T = nextSheet v j n bits (B j) D T)
    (d : ℕ) (hd : d ≤ a.val-5) :
    {name} u n a bits A C {pad}S d = {name} v n a bits B D {pad}S d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    let j := a.val-(d+1)
    have lo : 5 ≤ j := by unfold j; omega
    have hi : j < 11 := by unfold j; omega
    have recEq := ih (by omega)
    refine ({name}.eq_2 u n a bits A C {pad}S d).trans (Eq.trans ?_ ({name}.eq_2 v n a bits B D {pad}S d).symm)
    have step := h j lo hi (boosted ({name} u n a bits A C {pad}S d))
    exact {'(congrArg (fun X => spare X 12) step)' if batch else 'step'}.trans (congrArg (fun T => {fn}) recEq)
#print axioms {name}Congr
"""
t=t.replace('import Uniform2754ChainPrefixProofCrowd','import Uniform2753SameLateStep')
end=s[s.index('end Flexible'):]
Path('Uniform2753RunCongr.lean').write_text(t+end)
t=header.replace('import Uniform2753SameLateStep','import Uniform2753RunCongr')+s[s.index('theorem runShared'):s.index('  induction d with')]+'''  apply runSheetCongr
  · exact fun j lo hi T => sameLateStep u n bits j C T lo hi
  · omega

'''+s[s.index('theorem sameSeed'):s.index('#eval IO.println "starting stepsShared"')]+s[s.index('theorem stepsShared'):s.rindex('  induction d with')]+'''  apply batchedRunCongr
  · exact fun j lo hi T => sameLateStep u n bits j C T lo hi
  · exact hd

'''+s[s.index('theorem shareFive'):]
Path('/tmp/primaryStates/abstract.src').write_text(t)
