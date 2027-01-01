import ReaderPhysicalChildren2752

/-! ReaderPhysicalNonce2752.md. Check the two short prefixes of the submitted table. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open _root_.Alias29.U2752.SignerLog (sub image data_length base_eq layout_ok size_lt_limit)
open _root_.Alias29.U2752.Signer.Scan.Stores.Owner (Height)
open _root_.Alias29.U2752.Signer.Scan.Stores.Menu (High)
open _root_.Alias29.U2752.Signer.OwnerTip (w)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (tipLimit)
open Short2755.Primary.RootGame.FitsCert (P)
open MenuRisk (Width)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 5000

namespace SquareTable

def prefixOK (n m : ℕ) (xs : List (BitVec 8)) :=
  (xs.take n).all (fun b => decide (b.toNat < m))

theorem bound17 : prefixOK 548 17 (image.data.drop (84*256)) = true := by
  refine (congrArg (prefixOK 548 17) (skip 84 _)).trans ?_
  decide +kernel

theorem bound15 : prefixOK 422 15 (image.data.drop (84*256)) = true := by
  refine (congrArg (prefixOK 422 15) (skip 84 _)).trans ?_
  decide +kernel

theorem shortRead (input : ShrincsGolf.Input sub.sizes .sign) {s : MachineState}
    (high : High (initialState sub .sign input) s)
    {n m : ℕ} (hn : n ≤ 548)
    (ok : prefixOK n m (image.data.drop (84*256)) = true) (j : ℕ) (hj : j < n) :
    (s.getByte (w (0xffb400+j))).toNat < m := by
  have pos : 84*256+j < image.data.length := by rw [data_length]; omega
  have rd : (initialState sub .sign input).getByte
      (BitVec.ofNat 64 (dataBase image + (84*256+j))) = image.data[84*256+j] :=
    initialState_sign_getByte_data sub input layout_ok size_lt_limit _ pos
  rw [base_eq,← Nat.add_assoc] at rd
  have atByte : j < ((image.data.drop (84*256)).take n).length := by
    rw [List.length_take,List.length_drop,data_length]
    omega
  unfold prefixOK at ok
  have good := List.all_eq_true.mp ok _ (List.getElem_mem atByte)
  rw [List.getElem_take,List.getElem_drop] at good
  have eq : s.getByte (w (0xffb400+j)) =
      (initialState sub .sign input).getByte (w (0xffb400+j)) := by
    rw [MachineState.getByte,MachineState.getByte,high]
    rw [alignToDword_toNat,w,BitVec.toNat_ofNat]
    omega
  rw [eq]
  change ((initialState sub .sign input).getByte
    (BitVec.ofNat 64 (0xff6000 + 84*256 + j))).toNat < m
  rw [rd]
  exact of_decide_eq_true good

theorem bounded (input : ShrincsGolf.Input sub.sizes .sign) {s : MachineState}
    (high : High (initialState sub .sign input) s) {p : P} (h : Height)
    (size : (width p).owners = h.count) {t : Fin 6} (ht : t.val < 2)
    (k : Fin 25) (n : ℕ) (bound : n < tipLimit h)
    (ix : k.val = (s.getByte (w (0xffb400+(2*n+t.val)))).toNat) :
    k.val < (width p).length t := by
  cases h with
  | four =>
    change (width p).owners = 16 at size
    rw [ownerCount] at size
    simpa [width,size,Width.length,ht] using k.isLt
  | five =>
    change (width p).owners = 32 at size
    change n < 274 at bound
    rw [ownerCount] at size
    rw [ix]
    simpa [width,size,Width.length,ht] using
      shortRead input high (by decide : 548 ≤ 548) bound17 (2*n+t.val) (by omega)
  | six =>
    change (width p).owners = 64 at size
    change n < 211 at bound
    rw [ownerCount] at size
    rw [ix]
    simpa [width,size,Width.length,ht] using
      shortRead input high (by decide : 422 ≤ 548) bound15 (2*n+t.val) (by omega)

#print axioms bound17
#print axioms bound15
#print axioms shortRead
#print axioms bounded
end SquareTable
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
