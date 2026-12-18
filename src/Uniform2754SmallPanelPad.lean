import Uniform2754SmallPanelLast
import Mathlib.Tactic.Eval
namespace Uniform2754.Small.Panel.EndFast
open ChainCompact ChainCompact.Full Batch.Terminal Short2755.Primary.RootGame.Alias29.Paths
set_option maxHeartbeats 2500000
set_option maxRecDepth 30000
set_option exponentiation.threshold 240000

def data (q k n w h : ℕ) :=
  let v := ChainGuard.dyadic q k n w h
  (v 0,spreadAt (fun j => v (min 65 (j-6))) 83)

abbrev Dictionary := ∀ q k n w h : ℕ, {v : ℕ × ℕ // v = data q k n w h}

def result (o : Mix.Outcome) (m : ℕ) (a : ℕ × ℕ) :=
  let e : Cell.Entry := ⟨m,1,o.raw,0,0⟩
  let z := spreadAt (fun j => Cell.coeff e (11-j)) 12
  let v := if z=0 then 0 else ((z * a.2) >>> (1536*(18-m))) % Batch.Terminal.base^65
  Cell.mass e*a.1 + ((Cell.fixed e*a.1*ones + v) <<< 1536)

theorem resultEq (o : Mix.Outcome) (m q k n w h : ℕ) :
    result o m (data q k n w h) = Batch.Terminal.word o m (ChainGuard.dyadic q k n w h) := by
  rfl

def lookup (db : Dictionary) (q : ℕ) (s : Mix.State) (t l : ℕ) (o : Mix.Outcome) :=
  let d := Mix.next s t l o
  canon (t+l) fun m =>
    canon d.k fun k => canon (q-Mix.count d) fun n =>
    canon d.w fun w => canon d.h fun h =>
      result o m (db q k n w h).val

theorem lookupEq (db : Dictionary) (q : ℕ) (s : Mix.State) (t l : ℕ) (o : Mix.Outcome) :
    lookup db q s t l o = item q s t l o := by
  simp only [lookup,item,canon_eq,(db _ _ _ _ _).property,resultEq]
#print axioms lookupEq
end Uniform2754.Small.Panel.EndFast
