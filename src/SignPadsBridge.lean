import SignPadsLaunch
import SignPadsFirst

/-! Identify the missing tree traversal precisely between two executed
segments on the way to the first selected HT3 path. -/
namespace Alias29.U2752.Signer.Scan.PathWire
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.Contest
open Uniform2752
open Uniform2752.Digest (Mark Place)
open Alias29.U2752.HT3
open LeafMark (Runs)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
attribute [local irreducible] SaltWire.index

/-- Remaining obligation at the first parent seek. The search reaches root
combine with a readable first match. Include the root comparison and return
in the cycle allowance, although their instructions are proved in `root_setup`. -/
def ToRoot (h : Hash) (w : MachineState) (token : Mark) (blocks cycles : Nat) : Prop :=
  ∃ s m n i j a c, Runs .sign h w s a c blocks ∧ c + Root.successCost n i j ≤ cycles ∧
    Root.Ready s 0x5808 0x1010 m n ∧ TopCombine.First (TopBatch.prepared s) m n i j ∧
    Root.Readable s i j ∧ Root.Workspace w s ∧ SamePads w s ∧ Root.mark s i j = token

/-- From the loaded signer through the first admission at 0x1b48. Apart
from reaching root and identifying the first admitted salt, this requires
no assumptions on memory or on the initial, intermediate or final states. -/
theorem loaded_admitted (sk : SecretKey) (msg : Message) (h : Hash)
    {token : Mark} {blocks cycles n r : Nat} {p : Place}
    (seek : let z := initialState legacy2752 .sign (sk,msg)
      ∀ w i j, Runs .sign h z w i j 380724 → i ≤ 31226469 → j ≤ 89047881 →
        Launch.First sk h w → Alias29.U2752.Retained.Range h z w 0 389340 i → Root.Workspace z w →
        SamePads z w → ZeroPads w → ToRoot h w token blocks cycles)
    (slots : n+r+1 = 2^25)
    (skip : let z := initialState legacy2752 .sign (sk,msg)
      ∀ d, n < d → d ≤ n+r →
        Digest.select token [] (h (SaltWire.index z h (2^25 - (d+1)))) = none)
    (hit : let z := initialState legacy2752 .sign (sk,msg)
      Digest.select token [] (h (SaltWire.index z h (2^25 - (n+1)))) = some p) :
    let z := initialState legacy2752 .sign (sk,msg)
    ∃ t i c, Runs .sign h z t i c (380724 + blocks + 1 + (r+1)) ∧
      c ≤ 89047881 + cycles + 55655 + (378*(r+1) + 424) ∧
      Admitted z h token n 25 [] p t := by
  intro z
  obtain ⟨w,i,j,launch,hi,hj,first,marks,space,pads,zero⟩ :=
    Launch.loaded_signer_pads sk msg h
  obtain ⟨s,m,d,x,y,a,c,run,price,ready,matchAt,safe,kept,same,tok⟩ :=
    seek w i j launch hi hj first marks space pads zero
  have workspace : Root.Workspace z s :=
    ⟨kept.state,fun x hx => (kept.frame x hx).trans (space.frame x hx)⟩
  obtain ⟨v,k,e,setup,_,he,_,live⟩ :=
    root_setup ready matchAt safe workspace (same.zero zero) h
  rw [tok] at live
  have start : Live z h token (paddedInv z h token) (n+r+1) 26 ([],fun _ => 0) v := by
    rw [slots]
    exact live
  obtain ⟨t,u,b,tail,bound,out⟩ := admitted (k := 25) start skip hit
  exact ⟨t,_,_,LeafAll.join (LeafAll.join (LeafAll.join launch run) setup) tail,
    by omega,out⟩

#print axioms loaded_admitted
end Alias29.U2752.Signer.Scan.PathWire
