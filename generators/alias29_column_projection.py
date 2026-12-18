"""Specialize generic independent-table and private-coin arguments from the 2756 sources."""
from pathlib import Path
src=Path('../../../../hybrid-sub/submission/ShrincsGolfCandidate/S2795')
gen=(src/'RedProjGen.lean').read_text()
game=(src/'RedProjGame.lean').read_text()
def between(s,start,end):
    i=s.index(start)
    return s[i:s.index(end,i)]
def output(suffix,imports,body,checks):
    pre=''.join('import '+p+'\n' for p in imports)+'''/- Independent tables and private coins, adapted from S2795.RedProjGen and RedProjGame.
Regenerate via alias29_column_projection.py. -/
namespace Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899
open Counter92 (Salt)
open _root_.Alias29.Digest (Answer)
open _root_.Alias29.Images _root_.Alias29.Contest
open scoped ENNReal
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000
set_option exponentiation.threshold 10000

'''
    Path('Alias29Column'+suffix+'.lean').write_text(pre+body+'\n'+''.join('#print axioms '+c+'\n' for c in checks.split())+'end Short2755.Primary.RootGame.Alias29.External.Projection\n')
output('Random',['Alias29ColumnOpponent','ShrincsGolfCandidate.Bgs4.Ext2899.R97ProbBase'],
       between(gen,'theorem evalSPMF_bind_congr_support','/-! ### Uniform answers').replace('Budgets.absorb','_root_.Alias29.Contest.absorb')+
       between(gen,'noncomputable def unifFiber','/-! ### Salts')+
       between(game,'noncomputable def cb','section\nvariable (w : Plant)').replace('Sizes95.signature','candidate.sizes.signature').replace('coinOf','coin').replace('Tape','Coins'),
       'tab_absorb unif_fiber_split TS_absorb')
body=between(gen,'abbrev DigTab','/-! ### The tables of the digest game')
body=body.replace('GoodDigest','Answer').replace('RVal','Salt').replace('hMsgFrame_wireHMsg','frame_msg').replace('wireHMsg_of_hMsgFrame','frame_eq.mp').replace('wireHMsg','msg').replace('hMsgFrame','frame').replace('ofR r','r').replace('rw [ofR_injective a, b]','rw [a, b]')
body=body.replace('obtain rfl := frame_eq.mp hx','have ex := frame_eq.mp hx\n      subst x').replace('obtain rfl := frame_eq.mp hmq','have eq := frame_eq.mp hmq\n    subst q')
body=body.replace('accDist (decPrm dec)','decodeLaw dec').replace(', R97ProbBase.evalSPMF_bind_left (accDist_decPrm dec).symm','')
body=body.replace('rw [mem_support_iff, ← probOutput_evalSPMF, ← accDist_decPrm, probOutput_evalSPMF, ← mem_support_iff]; exact h','exact h')
body='''variable (dec : BitVec 256 → Option Answer)
noncomputable def decodeLaw := dec <$> ($ᵗ BitVec 256 : ProbComp (BitVec 256))
'''+body
body=body.replace('variable (dec : BitVec 256 → Option Answer)','attribute [local irreducible] frame\nvariable (dec : BitVec 256 → Option Answer)')
a=body.index('theorem absorbs_SH')
output('Split',['Alias29ColumnMerge'],'''attribute [local irreducible] frame tab
variable (dec : BitVec 256 → Option Answer)
'''+body[a:],'hash_split dec_fib')
# Separate the large finite type arguments from the update proofs.
a=body.index('/-- The hash with')
b=body.index('/-- The fresh answers, digest table')
c=body.index('theorem absorbs_SH')
output('Draws',['Alias29ColumnMessage','Alias29ColumnRandom'],body[:a],'ST SF')
helpers='''section
variable {Q A X Y : Type} [DecidableEq Q] [DecidableEq A] [DecidableEq X]
def overlay (read : Q → Option A) (g : Q → Y) (fib : A × X → Y) (T : A → X) (q : Q) :=
  match read q with
  | some a => fib (a,T a)
  | none => g q
theorem update_o (read : Q → Option A) (g : Q → Y) (fib : A × X → Y) (T : A → X)
    (q : Q) (h : read q = none) (y : Y) :
    Function.update (overlay read g fib T) q y = overlay read (Function.update g q y) fib T := by
  funext j
  by_cases e : j = q
  · subst j
    simp only [Function.update_self,overlay,h]
  · simp only [Function.update_of_ne e,overlay]
theorem update_i (read : Q → Option A) (g : Q → Y) (fib : A × X → Y) (T : A → X)
    (q : Q) (a : A) (h : ∀ j, read j = some a ↔ q = j) (x : X) (y : Y) :
    Function.update (overlay read g fib T) q y =
      overlay read g (Function.update fib (a,x) y) (Function.update T a x) := by
  funext j
  by_cases e : j = q
  · subst j
    simp only [Function.update_self,overlay,(h q).mpr rfl]
  rw [Function.update_of_ne e]
  unfold overlay
  cases hj : read j with
  | none => rfl
  | some b =>
    have ne : b ≠ a := fun eq => e ((h j).mp (eq ▸ hj)).symm
    simp only [Function.update_of_ne ne,Function.update_of_ne
      (show (b,T b) ≠ (a,x) from fun t => ne (congrArg Prod.fst t))]
end
noncomputable def mergeH (g : Hash) (fib : FibTab) (T : DigTab) : Hash := overlay frame g fib T
theorem mergeH_hMsg (g : Hash) (fib : FibTab) (T : DigTab) (r : Salt) (m : Message) :
    mergeH g fib T (msg r m) = fib ((r,m),T (r,m)) := by
  simp only [mergeH,overlay,frame_msg]
theorem mergeH_other (g : Hash) (fib : FibTab) (T : DigTab) {q : Query} (h : frame q = none) :
    mergeH g fib T q = g q := by simp only [mergeH,overlay,h]
theorem mergeH_update_N (g : Hash) (fib : FibTab) (T : DigTab) {q : Query} (hq : frame q = none) (u : BitVec 256) :
    Function.update (mergeH g fib T) q u = mergeH (Function.update g q u) fib T :=
  update_o frame g fib T q hq u
theorem mergeH_update_H (g : Hash) (fib : FibTab) (T : DigTab)
    (r : Salt) (m : Message) (o : Option Answer) (v : BitVec 256) :
    Function.update (mergeH g fib T) (msg r m) v =
      mergeH g (Function.update fib ((r,m),o) v) (Function.update T (r,m) o) :=
  update_i frame g fib T (msg r m) (r,m) (fun _ => frame_eq) o v
'''
helpers=helpers.replace('overlay frame g fib T','overlay frame (fun q => g q) fib T').replace('update_o frame g fib T','update_o frame (fun q => g q) fib T').replace('update_i frame g fib T','update_i frame (fun q => g q) fib T')
cut=helpers.index('noncomputable def mergeH')
output('Overlay',['Alias29ColumnDraws'],helpers[:cut],'update_i')
v=helpers.index('theorem mergeH_update_N')
config="""set_option maxHeartbeats 85000
set_option maxRecDepth 1200
attribute [local irreducible] frame msg
variable (dec : BitVec 256 → Option Answer)
"""
output('Updates',['Alias29ColumnMixed'],config+helpers[v:],'mergeH_update_H')
output('Merge',['Alias29ColumnUpdates'],config+body[b:c],'SH')
mstart=helpers.index('theorem mergeH_hMsg')
mdef=helpers[cut:mstart].replace('overlay frame','@overlay Query (Salt × Message) (Option Answer) (BitVec 256) frame')
output('Mixed',['Alias29ColumnOverlay'],config+mdef,'mergeH')
