import Uniform2754SmallPanelBook
namespace Uniform2754.Small.Panel.EndFast
open ChainCompact ChainCompact.Full Short2755.Primary.RootGame.Alias29.Paths
set_option maxHeartbeats 2400000
set_option maxRecDepth 30000
set_option exponentiation.threshold 240000

def prices (q : ℕ) (d : Mix.State) :=
  canon d.k fun k => canon (q-Mix.count d) fun n =>
  canon d.w fun w => canon d.h fun h => ChainGuard.dyadic q k n w h

theorem prices_eq (q : ℕ) (d : Mix.State) : prices q d = Page.terminal q d := by
  simp only [prices,canon_eq]
  rfl

def item (q : ℕ) (s : Mix.State) (t l : ℕ) (o : Mix.Outcome) :=
  let d := Mix.next s t l o
  canon (t+l) fun m =>
    canon d.k fun k => canon (q-Mix.count d) fun n =>
    canon d.w fun w => canon d.h fun h =>
      Batch.Terminal.word o m (ChainGuard.dyadic q k n w h)

def run (blob : Blob) (q u : ℕ) (s : Mix.State) (t l r : ℕ) :=
  let os := End.cells (s.k+(t+l)) (blob (Packed.shape u 10) s.k r (t+l))
  (os.map (item q s t l)).sum

theorem eq (blob : Blob) (p : Page.Store) (q u : ℕ) (s : Mix.State) (t l r : ℕ) :
    run blob q u s t l r = Batch.termRole blob p q u s t l r false := by
  unfold run item
  simp only [canon_eq,Batch.termRole,destination,if_true]
  rfl
#print axioms eq
end Uniform2754.Small.Panel.EndFast
