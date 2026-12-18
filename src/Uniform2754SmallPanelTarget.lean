import Uniform2754SmallCohort
namespace Uniform2754.Small.Panel
open ChainCompact ChainCompact.Full Short2755.Primary.RootGame.Alias29.Paths
open _root_.Alias29.Radix Finset
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
set_option exponentiation.threshold 240000

def goalWord (u tag : ℕ) := Widen.fast (Cell.decoded ⟨0,1,0,tag,u⟩)

theorem wordEq (u tag : ℕ) : goalWord u tag = End.assemble 1536 (value 20 u tag) 66 := by
  have e : Cell.decoded ⟨0,1,0,tag,u⟩ = response 20 u tag := by
    rw [Cell.decoded,Cell.lift49_eq,inflate_eq,Cell.geom]
    rfl
  rw [goalWord,e,Widen.fast_eq,End.assemble_eq,End.assemble_eq]
  unfold encode
  apply sum_congr rfl
  intro i hi
  rw [fieldAt_eq]
  have r := response_read 20 u tag i (by decide) (mem_range.mp hi)
  exact congrArg (fun a => a * (2^1536)^i) r

def quickCode (p : Page.Store) (q b : ℕ) (s : Mix.State) (high : Bool) :=
  p.tags b (Address.addr q b s high)

theorem quickEq (p : Page.Store) (q b : ℕ) (s : Mix.State) (high : Bool) :
    quickCode p q b s high = Page.code p q b s high := by
  rw [quickCode,Address.addr_eq];rfl

def quickTarget (p : Page.Store) (q b : ℕ) (s : Mix.State) (high : Bool) : Price :=
  canon (quickCode p q b s high % 2^52) fun tag =>
    ⟨goalWord (p.shape b s.k (slot tag)) tag,2^293⟩

theorem target_eq (p : Page.Store) (q b : ℕ) (s : Mix.State) (high : Bool) :
    quickTarget p q b s high = target p q b s high := by
  rw [quickTarget,canon_eq,quickEq,wordEq]
  rfl
#print axioms target_eq
end Uniform2754.Small.Panel
