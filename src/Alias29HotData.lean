import Alias29HotSelect
import Alias29ReadWords
namespace Alias29.Images.Hot
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option maxHeartbeats 300000
set_option maxRecDepth 6500

theorem table_load {s : MachineState} (hl : At s 16736256 Alias29.Images.lut) : Table s := by
  intro i hi
  have e : s.getWord32 (BitVec.ofNat 64 (16736256+4*i)) = BitVec.ofNat 32 (lutWord i) := by
    refine word32 _ _ _ (by omega) (by omega) ?_
    intro j hj
    have h : 4*i+j < Alias29.Images.lut.length := by rw [Alias29.Images.lut,List.length_ofFn];omega
    rw [Nat.add_assoc,hl _ h]
    unfold Alias29.Images.lut at h ⊢
    simp only [List.getElem_ofFn]
    rw [show (4*i+j)/4=i by omega,show (4*i+j)%4=j by omega]
  rw [e, BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show lutWord i < 2^32 by unfold lutWord;omega)]
  rfl

def constWord : Nat → Word
  | 0 => 1125832914180000
  | 1 => 4611602113846453125
  | 2 => 87300939375
  | 3 => 274941996890625
  | 4 => 33546
  | 5 => 432608196
  | 6 => 108098
  | _ => 9223204227692906250

theorem roRange {i j : Nat} (hi : i < 8) (hj : j < 8) : 512+8*i+j < ro.length := by
  rw [ro,unpack_len];omega

theorem roByte : ∀ i : Nat, ∀ hi : i < 8, ∀ j : Nat, ∀ hj : j < 8,
    ro[512+8*i+j]'(@roRange i j hi hj) = (constWord i).extractLsb' (8*j) 8 := by
  simp only [ro,unpack,List.getElem_ofFn]
  decide +kernel

theorem roWord {s : MachineState} (hr : At s 16775792 ro) (i : Nat) (hi : i < 8) :
    s.getMem (BitVec.ofNat 64 (16776304 + 8*i)) = constWord i := by
  refine word64 _ _ _ (by omega) (by omega) ?_
  intro j hj
  rw [show 16776304 + 8*i+j = 16775792+(512+8*i+j) by omega,
      hr _ (@roRange i j hi hj),roByte i hi j hj]

theorem preload_constants {s : MachineState} (hr : At s 16775792 ro) : Consts (boot.res.toState s) :=
  ⟨roWord hr 0 (by decide),roWord hr 1 (by decide),roWord hr 7 (by decide),
   roWord hr 2 (by decide),roWord hr 3 (by decide),roWord hr 4 (by decide),
   roWord hr 5 (by decide),roWord hr 6 (by decide)⟩

theorem preload_table {s : MachineState} (ht : Table s) : Table (boot.res.toState s) := by
  intro i hi
  rw [← ht i hi]
  unfold MachineState.getWord32
  congr 2
  apply Result.toState_getMem_frame
  intro p hp
  have h : 16736256 ≤ (alignToDword (BitVec.ofNat 64 (16736256 + 4*i))).toNat := by
    rw [alignToDword_toNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show 16736256+4*i < 2^64 by omega)]
    omega
  change p ∈ [_,_,_,_,_,_] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> intro e <;> rw [e] at h <;> revert h <;> simp only [Addr.eval] <;> decide

theorem initialTables (sk : SecretKey) (msg : Message) :
    Table (initialState candidate .sign (sk,msg)) ∧
      At (initialState candidate .sign (sk,msg)) 16775792 ro :=
  ⟨table_load (s := initialState candidate .sign (sk,msg)) (lutAt (initialSign sk msg)),roAt (initialSign sk msg)⟩
#print axioms initialTables
#print axioms preload_constants
end Alias29.Images.Hot
