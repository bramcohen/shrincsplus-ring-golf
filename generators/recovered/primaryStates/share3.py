from pathlib import Path
p=Path('Uniform2753ShareFive.lean')
s=p.read_text()
h=s[:s.index('/--')]
e=s[s.index('end Flexible'):]
a=s[s.index('/--'):s.index('theorem sameSeed')]
a=a.replace('  rw [groupedDeck n u j hi,groupedDeck n 16 j hi]', '  have decks : sourceDeck n u j = sourceDeck n 16 j := by\n    rw [groupedDeck n u j hi,groupedDeck n 16 j hi]\n    have ne : j ≠ 1 := by omega\n    simp only [repWidth, if_neg ne]\n  rw [decks]')
a=a.replace('  have hr : repWidth u j = repWidth 16 j := by interval_cases j <;> rfl\n  simp only [hr,','  simp only [')
b=s[s.index('theorem sameSeed'):s.index('  simp only [batchedRun]')]+'''  generalize Kernel.combined activeDates (seed Z 16 n bits C) = S
  suffices ∀ d : ℕ, d ≤ 3 →
      batchedRun u n 8 bits (sourceDeck n u) C 12 S d =
      batchedRun 16 n 8 bits (sourceDeck n 16) C 12 S d from this 3 le_rfl
  intro d hd
  induction d with
  | zero => rfl
  | succ d ih =>
    have lo : 5 ≤ (8 : Fin 11).val - (d+1) := by change 5 ≤ 8-(d+1);omega
    have hi : (8 : Fin 11).val - (d+1) < 11 := by omega
    simp only [batchedRun, ih (by omega), sameLateStep u n bits _ C _ lo hi]
#print axioms shareFive
'''
b=b.replace('    rw [runSheet,runSheet,ih (by omega),sameLateStep u n bits _ C _ (by omega) (by omega)]','''    have hj : 5 ≤ a.val-(d+1) := by omega
    have hk : a.val-(d+1) < 11 := by omega
    simp only [runSheet,ih (by omega),sameLateStep u n bits _ C _ hj hk]''')
Path('Uniform2753SameLateStep.lean').write_text(h+'set_option Elab.async false\n'+a+'#print axioms sameLateStep\n'+e)
p.write_text('import Uniform2753SameLateStep\n'+h[h.index('namespace Short'):]+b+e)
