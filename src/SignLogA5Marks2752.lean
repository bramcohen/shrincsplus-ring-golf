import Uniform2752JoinLeafDetChain
import SignLogLeafPrefix2752
import SignLogPacketClass2752

/-! See SignLogA5Marks2752.md. -/
namespace Alias29.U2752.LowerLeaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Wire (mkQuery query_word)
open Signer.Scan.Attached (Layer)
open SignerLog.Scan.TargetStages (stop permitted)
open SignerLog.Scan.TargetStages.Issue (Prefix TracePrefix)
open SignerLog.Scan.TargetStages.Packets (w0 chain_permitted)
open SignerLog.Leaf (Invariant relink)
open LeafMark.Fold (total)
set_option autoImplicit false
set_option maxRecDepth 19000
set_option maxHeartbeats 1900000

variable {l : Layer} {s t : MachineState} {i d : ℕ} {h : Hash} {qs : List Query}

theorem AskedRun.linked (run : AskedRun h s t i qs) (inv : Invariant l s) (r : Word) :
    Invariant l t ∧ Prefix SignerLog.image h (stop l) (relink r s) (relink r t) i ∧
      TracePrefix h (stop l) (relink r s) (relink r t) i qs := by
  induction run with
  | steps st => exact ⟨(inv.steps r st).1,inv.ordinary_prefix r h st⟩
  | @hash s op mode valid =>
    have go := (inv.fetched op).2.1.no_stop r
    obtain ⟨next,ask,eq⟩ := inv.hash r (h (hashInput s)) op mode valid
    have x := Prefix.hash (h := h) go ask.op ask.mode ask.valid
    have y := TracePrefix.hash (h := h) go ask.op ask.mode ask.valid
    rw [ask.input] at x y
    rw [← eq]
    exact ⟨next,x,y⟩
  | trans _ _ first last =>
    obtain ⟨mid,f,x⟩ := first inv
    obtain ⟨next,g,y⟩ := last mid
    exact ⟨next,f.trans g,x.trans y⟩

private theorem high (x y : Word) (n : ℕ) (big : 12 ≤ n) :
    (x ||| (y <<< n)).toNat % 4096 = x.toNat % 4096 := by
  have eq : (x ||| (y <<< n)).setWidth 12 = x.setWidth 12 := by
    ext i hi
    have small : i < n := by omega
    simp [BitVec.getElem_setWidth,BitVec.getElem_shiftLeft,small,
      show ¬ n ≤ i by omega,show i < 64 by omega]
  have out := congrArg BitVec.toNat eq
  rw [BitVec.toNat_setWidth,BitVec.toNat_setWidth] at out
  exact out

theorem PacketExit.low (p : PacketExit l s t) : (t.getReg .x30).toNat % 4096 = 0 := by
  rw [p.hdr,word,high _ _ 28 (by decide),BitVec.or_comm,high _ _ 16 (by decide)]
  cases l <;> rfl

theorem markAllowed (a : Uniform2752.Reuse.Mask.Addr) (low : (s.getReg .x30).toNat % 4096 = 0) :
    permitted a (mkQuery 1 le_rfl (LeafMark.packet s)) := by
  have eq : w0 (mkQuery 1 le_rfl (LeafMark.packet s)) % 4096 = 0 := by
    rw [w0,query_word 1 le_rfl _ (by decide)]
    simp only [LeafMark.packet,if_true]
    rw [BitVec.or_comm,← BitVec.or_assoc,high _ _ 33 (by decide),
      high _ _ 40 (by decide)]
    exact low
  exact chain_permitted a rfl (by omega) (by omega)

def AllowedRun (a : Uniform2752.Reuse.Mask.Addr) (h : Hash) (s t : MachineState) (i : ℕ) (qs : List Query) :=
  AskedRun h s t i qs ∧ ∀ q ∈ qs, permitted a q

theorem marksQueries (a : Uniform2752.Reuse.Mask.Addr) {f1 f2 : Word} {k : Nat} {s1 s2 u1 u2 : MachineState}
    (hd : d < chains l) (n : ℕ) (cap : k+n = rounds l)
    (q1 : ViaMarks l h f1 d k s1 u1) (q2 : ViaMarks l h f2 d k s2 u2)
    (A : MAgree d s1 s2) (low : (s1.getReg .x30).toNat % 4096 = 0) :
    MAgree d u1 u2 ∧ ∃ xs : List Query, xs.length = n ∧
      AllowedRun a h s1 u1 (total (roundSteps l f1 d) k n) xs ∧
      AllowedRun a h s2 u2 (total (roundSteps l f2 d) k n) xs := by
  induction n generalizing k s1 s2 with
  | zero =>
    rw [q1.stop' cap,q2.stop' cap]
    exact ⟨A,[],rfl,⟨.steps (.refl _),by simp⟩,⟨.steps (.refl _),by simp⟩⟩
  | succ n ih =>
    have hk : k < rounds l := by omega
    obtain ⟨e1,t1,r1,rest1⟩ := q1.head hk
    obtain ⟨e2,t2,r2,rest2⟩ := q2.head hk
    obtain ⟨next,hdr,w,code,left,right⟩ := turn_queries e1 e2 hd hk r1 r2 A
    obtain ⟨last,xs,len,⟨lrun,ok⟩,rrun,_⟩ :=
      ih (k := k+1) (by omega) rest1 rest2 next (by rw [hdr]; exact low)
    have safe := markAllowed (s := w) a (by rw [code]; exact low)
    have all : ∀ q ∈ [mkQuery 1 le_rfl (LeafMark.packet w)] ++ xs, permitted a q := by
      intro q mem
      rcases List.mem_append.mp mem with m|m
      · rw [List.mem_singleton.mp m]
        exact safe
      · exact ok q m
    exact ⟨last,[mkQuery 1 le_rfl (LeafMark.packet w)] ++ xs,by simp [len],⟨left.trans lrun,all⟩,right.trans rrun,all⟩

#print axioms AskedRun.linked
#print axioms PacketExit.low
#print axioms markAllowed
#print axioms marksQueries
end Alias29.U2752.LowerLeaf
