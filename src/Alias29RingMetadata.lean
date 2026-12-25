import Alias29RingInvoke
import Alias29JointContract
import Alias29SrProfile
namespace Alias29.Images.Ring
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option maxHeartbeats 210000
set_option maxRecDepth 4200

open FieldTree ShrincsGolfCandidate.S2795.Wire
open Dp (MemEqOutside)
set_option linter.unusedSimpArgs false
open ShrincsGolfCandidate.S2795.Scheme

open FieldTree.Sr
theorem profiles {s : MachineState} (d : At s 16736256 signData) :
    At s Pre.RO_MS ms := by
  have e := At.right (l:=lut ++ List.replicate 3516 0#8 ++ common) (r:=ms) d.left.left
  simp only [lut,common,alphabet,List.length_append,List.length_replicate,List.length_ofFn,unpack_len] at e
  exact e

theorem msTable {s : MachineState} (d : At s 16736256 signData) (h : Nat) (hh : h < 7) :
    MsTabAt s (BitVec.ofNat 64 (table h)) h := by
  have hd := profiles d
  unfold table Pre.RO_MS
  refine pageAt (by omega) (by omega) ?_ hh
  intro i hi
  have hik : 640*h+i < ms.length := by
    rw [List.length_take,List.length_drop] at hi
    omega
  rw [List.getElem_take,List.getElem_drop,Nat.add_assoc]
  exact hd _ hik

def metaBase (l : Nat) := Pre.RODATA_LO + 128*l

theorem metaEq : ∀ i < 64, ∀ j : Fin 8, (ro[8*i+j.val]?).getD 0 =
    (roWords.getD i 0).extractLsb' (8*j.val) 8 := by decide +kernel

theorem allMeta {s : MachineState} (d : At s 16736256 signData) (l : Nat) (hl : l < 4) :
    MetaAt s (BitVec.ofNat 64 (metaBase l)) l := by
  intro i hi
  have e := Pre.metaWord (roAt d) (8*(16*l+i)) (by omega) (by omega) _ (metaEq _ (by omega))
  unfold metaBase
  rw [← BitVec.ofNat_add, Nat.add_assoc,show 128*l+8*i=8*(16*l+i) by omega,BitVec.ofNat_add]
  exact e

def dp (s : MachineState) (l : Nat) := Dp.DpInMem s (Dp.dpA l) (htW l) (Dp.htV l)
theorem dp.keep {s t : MachineState} {l : Nat} (hl : l<4) (d : dp s l)
    (g : ∀ a : Word, 65536 ≤ a.toNat → a.toNat < 262144 → t.getMem a = s.getMem a) :
    dp t l := by
  have b : 65536 ≤ Dp.dpA l ∧ Dp.dpA l ≤ 163840 ∧ Dp.htV l ≤ 435 := by interval_cases l <;> decide
  intro k hk i hi
  rw [g _ (by rw [bv_ofNat_toNat_of_lt (by omega)];omega) (by rw [bv_ofNat_toNat_of_lt (by omega)];omega)]
  exact d k hk i hi

#print axioms allMeta
#print axioms msTable
end Alias29.Images.Ring
