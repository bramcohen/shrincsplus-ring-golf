import Alias29PkPhysical
namespace Alias29.Images.Tree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 3700
set_option maxHeartbeats 135000

theorem sectionData {s : MachineState} {b i n : Nat} {xs : List Byte} (h : At s b xs) :
    At s (b+i) ((xs.drop i).take n) := by
  intro j hj
  have hlen : i+j < xs.length := by rw [List.length_take,List.length_drop] at hj;omega
  rw [Nat.add_assoc,h _ hlen,List.getElem_take,List.getElem_drop]

theorem unpackData (n a i k d : Nat) (hn : i+k ≤ n)
    (he : a >>> (8*i) % 2^(8*k) = d) :
    ((unpack 8 n a).drop i).take k = unpack 8 k d := by
  apply List.ext_getElem
  · simp only [List.length_take,List.length_drop,unpack_len];omega
  · intro j _ h
    rw [unpack_len] at h
    simp only [List.getElem_take,List.getElem_drop,unpack,List.getElem_ofFn]
    apply BitVec.eq_of_toNat_eq
    rw [←he,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mul_add,Nat.shiftRight_add]
    generalize a >>> (8*i) = x
    rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,←Nat.mod_mul_right_div_self,
      ←Nat.mod_mul_right_div_self]
    rw [Nat.mod_mod_of_dvd _ (show 2^(8*j)*2^8 ∣ 2^(8*k) by
      rw [←pow_add];exact Nat.pow_dvd_pow _ (by omega))]

abbrev profile := (ms.drop 1920).take 640
structure Static (s : MachineState) (sk : SecretKey) (m p : Nat) : Prop where
  seed : At s 0 (bytes sk)
  metadata : At s m top
  masks : At s p profile

theorem keySeed (sk : SecretKey) : At (initialState candidate .keygen sk) 0 (bytes sk) := by
  have h : (bytes sk).length = 32 := by simp [bytes]
  unfold initialState
  exact At.loaded _ 0 (bytes sk) (by decide) (by rw [h];decide)
theorem keyStatic (sk : SecretKey) :
    Static (initialState candidate .keygen sk) sk 16776448 16776576 := by
  have hl : keygenData.length = 768 := by
    simp only [keygenData,top,ms,List.length_append,List.length_take,List.length_drop,unpack_len];decide
  have hb : 16776448 + keygenData.length + 8 < 2^64 := by rw [hl];decide
  have g := At.loaded initialMachine 16776448 keygenData (by decide) hb
  have d : At (initialState candidate .keygen sk) 16776448 keygenData := by
    have db : dataBase (candidate.image .keygen) = 16776448 := Keygen.facts.2
    unfold initialState
    simp only [db]
    exact g.writeLow (by omega) 0 32 sk (by decide)
  have right := At.right (l:=top) (r:=profile) d
  rw [show top.length = 128 from unpack_len ..] at right
  exact ⟨keySeed sk,At.left (l:=top) (r:=profile) d,right⟩

theorem signProfile {s : MachineState} (h : At s 16736256 signData) : At s 16772976 profile := by
  have g := At.right (l := lut ++ List.replicate 3516 0#8 ++ common) (r:=ms)
    (At.left (r:=List.replicate 256 0#8) (At.left (r:=ro) h))
  simp only [lut,common,alphabet,List.length_append,List.length_replicate,List.length_ofFn,unpack_len] at g
  exact sectionData (i:=1920) g

theorem signMeta {s : MachineState} (h : At s 16736256 signData) : At s 16776176 top := by
  have e : (ro.drop 384).take 128 = top := unpackData _ _ _ _ _ (by decide) (by decide +kernel)
  rw [←e]
  exact sectionData (i:=384) (roAt h)
#print axioms keyStatic
#print axioms signProfile
#print axioms signMeta
end Alias29.Images.Tree
