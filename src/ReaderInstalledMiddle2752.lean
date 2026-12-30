import Uniform2752ReaderCandidates
import Uniform2752CoupledTables

/-! Keep examined source lists and read only matched words. ReaderInstalledProducer2752 §4. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open ShrincsGolf
open Uniform2754.Calls.Wire (Ring)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

variable {V : Type} (h : Hash) (M : MData V)

def paint (r : Ring) (c : List (Src V) × BitVec 256) : List (Src V) × BitVec 256 :=
  (c.1, if M.Match r c then h (ringQuery r) else 0)

def middle : MData V :=
  {M with cands := fun r => (M.cands r).map (paint h M r)}

theorem preimage {r : Ring} {c : List (Src V) × BitVec 256}
    (mem : c ∈ (middle h M).cands r) :
    ∃ d ∈ M.cands r, paint h M r d = c :=
  List.mem_map.mp mem

theorem varSel (v : VarSel M) : VarSel (middle h M) := by
  constructor
  · intro r c j kind mem src
    obtain ⟨d,hd,rfl⟩ := preimage h M mem
    exact v.1 r d j kind hd src
  · intro r c a b j kind mem src
    obtain ⟨d,hd,rfl⟩ := preimage h M mem
    exact v.2 r d a b j kind hd src

theorem fixedIn (v : FixedIn M) : FixedIn (middle h M) := by
  intro r c a b x kind mem src
  obtain ⟨d,hd,rfl⟩ := preimage h M mem
  exact v r d a b x kind hd src

theorem uniqueM (v : UniqueM M) : UniqueM (middle h M) := by
  intro r c d mc md hc hd
  obtain ⟨x,hx,rfl⟩ := preimage h M mc
  obtain ⟨y,hy,rfl⟩ := preimage h M md
  exact congrArg (paint h M r) (v r x y hx hy hc hd)

theorem candWord : CandWord (middle h M) h := by
  intro r c mem hit
  obtain ⟨d,hd,rfl⟩ := preimage h M mem
  change M.Match r d at hit
  exact if_pos hit

#print axioms preimage
#print axioms varSel
#print axioms fixedIn
#print axioms uniqueM
#print axioms candWord
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
