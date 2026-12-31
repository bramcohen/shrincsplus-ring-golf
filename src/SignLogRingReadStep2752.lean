import SignLogRingReadSeries2752

/-! See docs/reduction/SignLogRingRead2752.md. -/
namespace Alias29.U2752.Signer.Scan.RingRows.Twin
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Verifier.Unary (Node)
open Alias29.U2752.Verifier
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2800000
variable {s t u v : MachineState} {h : Hash} {b n j i d : ℕ}

theorem offCell (keep : LogCharge.OffPacket s t) (k : ℕ) (hk : k ≤ 46) :
    atWord t (cell k) = atWord s (cell k) := by
  have base : 8192 ≤ (cell k).toNat ∧ (cell k).toNat ≤ 9664 := by
    simp only [cell,w,BitVec.toNat_ofNat]
    omega
  simp only [atWord,keep (cell k) (by omega),keep (cell k+8) (by rw [BitVec.toNat_add]; omega),
    keep (cell k+16) (by rw [BitVec.toNat_add]; omega)]

theorem target.tag_unique {m : ℕ} {p q : Word}
    (a : target s j m p) (z : target s j m q) : p = q := by
  rcases a with ⟨e,r⟩|⟨e,r⟩ <;> rcases z with ⟨f,l⟩|⟨f,l⟩ <;>
    first | exact r.trans l.symm | omega

theorem Series.succ (turn : Turn s t) (hj : j ≤ 45) (pos : s.getReg .x30 = slot j)
    (tag : s.getReg .x28 = w (b+256*(n+1))) (fit : b+256*(n+1) < 2^64)
    (call : Called t u (t.getReg .x28 - 256)) (off : LogCharge.OffPacket t u)
    (read : LinkRead h t u) (tail : Series h u v b n j) :
    Series h s v b (n+1) j := by
  have val := (turn.read hj pos 0 (by decide)).1
  have hold := turn.toHold.trans call.toHold
  have endAt : closeAt h (s.getMem 4096) (w b) (s.getReg .x3) (n+1) (regs s) =
      regs v := by
    have eq := tail.endValue
    rw [read.reset,closePlain,read.step,hold.mem 4096 (by decide),turn.mem 4096 (by decide),
      turn.serial,tag,tagDown fit,val.regs_eq,val.radix] at eq
    exact eq
  refine ⟨(turn.wide hj pos).trans ((show Wide t u from fun q hq => off q (by omega)).trans tail.wide),endAt,?_,?_,?_⟩
  · intro m hm k hk hit
    by_cases same : k = n+1
    · subst k
      have keep : atWord v (cell m) = atWord u (cell m) := by
        apply tail.keep m hm
        intro k hk h'
        have e := target.tag_unique hit ((target.move hold).mp h')
        have nat := congrArg BitVec.toNat e
        rw [w,w,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit,
          Nat.mod_eq_of_lt (by omega)] at nat
        omega
      rw [← tag] at hit
      rw [stepRadix,if_pos rfl,keep,offCell off m hm,(turn.read hj pos m hm).2.1 hit]
      exact endAt
    · have eq := tail.read m hm k (by omega) ((target.move hold).mpr hit)
      have rad : stepRadix u n k = 131 := by simp [stepRadix,read.reset]
      rw [hold.mem 4096 (by decide),rad] at eq
      rw [stepRadix,if_neg same]
      exact eq
  · intro m hm no
    have hit : ¬ target s j m (s.getReg .x28) := by rw [tag]; exact no _ le_rfl
    exact (tail.keep m hm (fun k hk e => no k (by omega) ((target.move hold).mp e))).trans
      ((offCell off m hm).trans ((turn.read hj pos m hm).2.2 hit))
  · intro X seed follows m hm k hk hit
    by_cases same : k = n+1
    · subst k
      have keep : atWord v (cell m) = atWord u (cell m) := by
        apply tail.keep m hm
        intro k hk h'
        have e := target.tag_unique hit ((target.move hold).mp h')
        have nat := congrArg BitVec.toNat e
        rw [w,w,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit,
          Nat.mod_eq_of_lt (by omega)] at nat
        omega
      rw [← tag] at hit
      rw [keep,offCell off m hm,(turn.read hj pos m hm).2.1 hit]
      exact seed
    · have step := follows n (Nat.lt_succ_self n)
      rw [stepRadix,if_pos rfl] at step
      have init : regs u = X n := by
        rw [read.step,turn.mem 4096 (by decide),turn.serial,tag,tagDown fit,
          val.regs_eq,val.radix,seed]
        exact step
      have rest : Follows h (u.getMem 4096) b n (stepRadix u n) X := by
        intro e he
        have eq := follows e (by omega)
        rw [stepRadix,if_neg (by omega)] at eq
        rw [hold.mem 4096 (by decide)]
        simpa only [stepRadix,read.reset,ite_self] using eq
      exact tail.paint X init rest m hm k (by omega) ((target.move hold).mpr hit)

#print axioms offCell
#print axioms target.tag_unique
#print axioms Series.succ
end Alias29.U2752.Signer.Scan.RingRows.Twin
