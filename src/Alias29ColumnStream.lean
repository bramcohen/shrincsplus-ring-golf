import Alias29ColumnInput
import Alias29StartSalt
import Alias29ColumnMessage
import Alias29ReadWords
namespace Short2755.Primary.RootGame.Alias29.External.Projection
open Counter92 (Salt)
open _root_.Alias29.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Wire
open scoped Classical
noncomputable section
set_option exponentiation.threshold 10000
set_option maxHeartbeats 200000
set_option maxRecDepth 2600
section
theorem limb {s : MachineState} {m : Message} (h : At s 48 (bytes m)) (k : Nat) (hk : k < 4) :
    s.getMem (BitVec.ofNat 64 (48+8*k)) = m.extractLsb' (64*k) 64 := by
  apply word64 _ _ _ (by omega) (by omega)
  intro j hj
  rw [Nat.add_assoc,h _ (by simp [bytes];omega)]
  simp only [bytes,List.getElem_map,List.getElem_range]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have p : 8*j+i < 64 := by omega
  simp only [BitVec.getLsbD_extractLsb',hi,p,decide_true,Bool.true_and]
  rw [show 8*(8*k+j)+i = 64*k+(8*j+i) by omega]

theorem layoutMsg (s : MachineState) (m : Message) (a : BitVec 256) (i : Word)
    (h : At s 48 (bytes m)) :
    Startup.stream s a i = msg (start a + (i.toNat:Salt)) m := by
  have x0 : s.getMem 48 = m.extractLsb' 0 64 := limb h 0 (by decide)
  have x1 : s.getMem 56 = m.extractLsb' 64 64 := limb h 1 (by decide)
  have x2 : s.getMem 64 = m.extractLsb' 128 64 := limb h 2 (by decide)
  have x3 : s.getMem 72 = m.extractLsb' 192 64 := limb h 3 (by decide)
  unfold Startup.stream
  rw [x0,x1,x2,x3]
  unfold Hot.query msg
  apply congrArg (mkQuery 1 (by decide))
  funext j
  match j with
  | 0 => rfl
  | 1 => exact (layout a i).1
  | 2 => exact (layout a i).2
  | 3 | 4 | 5 | 6 | _+7 => rfl

#print axioms layoutMsg
end

theorem stream (sk : SecretKey) (m : Message) (a : BitVec 256) (i : Word) :
    Startup.stream (initialState candidate .sign (sk,m)) a i = msg (start a + (i.toNat:Salt)) m := by
  exact layoutMsg (initialState candidate .sign (sk,m)) m a i (mData sk m)

theorem readStream (sk : SecretKey) (m : Message) (a : BitVec 256) (i : Word) :
    frame (Startup.stream (initialState candidate .sign (sk,m)) a i) =
      some (start a + (i.toNat:Salt),m) := (congrArg frame (stream sk m a i)).trans (frame_msg _ _)
#print axioms readStream
end
end Short2755.Primary.RootGame.Alias29.External.Projection
