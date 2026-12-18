import Alias29ColumnHandler
import Alias29ColumnSignal
namespace Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open _root_.Alias29.Images _root_.Alias29.Contest _root_.Alias29.TableRun
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open Counter92 (Salt)
open _root_.Alias29.Digest (Answer)
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 310000
set_option maxRecDepth 2900
set_option exponentiation.threshold 10000
abbrev View := Core Salt Message Answer
abbrev Starts := Message → Salt
variable (d : Dig) (r : Starts) (T : DigTab)
def chosen (m : Message) :=
  (ewalk d m (r m) T d.T 0 (fun _ => none)).1
def opening (m : Message) :=
  (chosen d r T m).bind (fun x => (T (x,m)).map (fun y => (x,y)))
def askHash (x : Salt) (m : Message) (c : View) :=
  (ehqLookup T x m (etouch d m r T c)).2
def askSign (m : Message) (c : View) :=
  (esignLookup T m (etouch d m r T c)).2
theorem askHash_ok (x : Salt) (m : Message) (c : View) (ok : TInv d r T c) :
    (ehqLookup T x m (etouch d m r T c)).1 = T (x,m) ∧
    TInv d r T (askHash d r T x m c) ∧
    (∀ a u, IsSignedAt (askHash d r T x m c) a u → IsSignedAt c a u) ∧
    (∀ g, T (x,m) = some g → (x,m,g) ∈ advSeen (askHash d r T x m c) ∨
      IsSignedAt (askHash d r T x m c) m x) := by
  obtain ⟨i,t,_,v⟩ := etouch_props d m r T c ok
  obtain ⟨e,j,_,l,p⟩ := ehqLookup_props i x m t
  exact ⟨e,j,fun a u h => v _ _ (l a u h),p⟩

theorem askSign_ok (m : Message) (c : View) (ok : TInv d r T c) :
    (esignLookup T m (etouch d m r T c)).1 = opening d r T m ∧
    TInv d r T (askSign d r T m c) ∧
    (∀ a u, IsSignedAt (askSign d r T m c) a u → IsSignedAt c a u ∨
      (a = m ∧ chosen d r T m = some u)) := by
  obtain ⟨i,t,_,v⟩ := etouch_props d m r T c ok
  obtain ⟨e,j,_,l,_⟩ := esignLookup_props i m t
  rw [i.hon m t] at e l
  exact ⟨e,j,fun a u h => (l a u h).imp_left (v a u)⟩
#print axioms askHash_ok
#print axioms askSign_ok
end
end Short2755.Primary.RootGame.Alias29.External.Projection
