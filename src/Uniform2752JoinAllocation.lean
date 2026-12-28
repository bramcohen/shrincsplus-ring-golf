import Uniform2752JoinAtIndex

/-! Instantiate the physical replay layout from three logical lengths
and the actual row capacities, including the shorter HT1 bottom row. -/

namespace Alias29.U2752.JoinSweep
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (base lists count count_le list_step list_span capacity seekPC)
open LowerFrames (modulus schedule choose)
open Uniform2752.JoinLabel (Fits)
open TopBatch.Next (Layout)
open JoinRecover (Child)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 20000

variable {l : Layer} {j i r m n : Nat}

theorem parent_fits (hi : j < count l) : Fits (modulus l (j/2)) := by
  cases l <;> simp only [count,choose,modulus,schedule] at hi ⊢ <;>
    split_ifs <;> first | (unfold Fits;decide) | omega

theorem leaf_mod (lo : count l/2 ≤ j) (hi : j < count l) : modulus l (j/2) = 1 := by
  cases l <;> simp only [count,choose,modulus,schedule] at lo hi ⊢ <;>
    split_ifs <;> first | rfl | omega

theorem start_align (hi : j < count l) : start l j%8 = 0 := (list_span hi.le).2.2

theorem buffer_align (hi : j < count l) : buffer l j%8 = 0 := by
  unfold buffer
  have := start_align hi
  omega

private theorem array_fit (lt : j < i) (hi : i < count l) (size : m ≤ capacity l i) :
    buffer l i%4 = 0 ∧ buffer l j+4*capacity l j ≤ buffer l i ∧
      buffer l i+4*m ≤ 2^24 := by
  have := buffer_align hi
  have := separation lt hi
  have := room hi
  have lo : start l i ≤ buffer l i := by unfold buffer;omega
  exact ⟨by omega,by omega,by omega⟩

theorem allocation (lo : 2 ≤ j) (hi : 2*j+1 < count l)
    (prior : r ≤ capacity l j) (rows : m ≤ capacity l (2*j)) (cols : n ≤ capacity l (2*j+1)) :
    ∃ g : TopBatch.Next.Layout, AtIndex l j g ∧ g.r = r ∧ g.m = m ∧ g.n = n ∧
      HT3.Loop.Bounds g (base (j/2)) (modulus l (j/2)) := by
  have lim := count_le l
  have here : j < count l := by omega
  have bot : 0xc0000 ≤ start l j := (list_span here.le).1
  have al := start_align here
  have buf := buffer_align here
  have extent := room here
  have size : start l j+32*(r+capacity l j) ≤ buffer l j := by unfold buffer;omega
  let g : TopBatch.Next.Layout :=
    ⟨base j,start l j,r,buffer l j,capacity l j,base (2*j),
      buffer l (2*j),m,buffer l (2*j+1),n,
      by unfold base;omega,by unfold base;omega,by omega,by omega,
      array_fit (by omega) (by omega) rows,array_fit (by omega) hi cols⟩
  refine ⟨g,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,?_,?_,size,parent_fits here⟩
  · change 0x2060 ≤ base (j/2) ∧ base (j/2)%8 = 0 ∧ base (j/2)+64 ≤ base j
    unfold base
    omega
  · exact ⟨by change base j%8 = 0;unfold base;omega,al⟩

#print axioms allocation
end
end Alias29.U2752.JoinSweep
