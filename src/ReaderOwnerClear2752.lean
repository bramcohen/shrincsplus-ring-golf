import ReaderOwnerWipe2752

/-! The clear state is chosen before seeing the owner row. See ReaderOwnerClear2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Isolated
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Alias29.Contest.SaltWire (Salt)
open Uniform2752.Digest (Place Mark)
open Stores.Menu (High)
open Attached.Route (height OwnerInputs)
open RingRows.LogCharge (AtClear)
open Retry.A5 (emptyChoices FreshCounters)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000

open Stores.RingMeta (SameInputs digitAt)
open Issue (Prefix ownerStop)
open Uniform2752.GiveUp.LogRows.Orders.OwnerModel (Inputs LoadsAt Represents)

def zeroInputs : Inputs := fun _ => (0,0)

structure Synthetic (input : ShrincsGolf.Input legacy2752.sizes .sign) (v : MachineState)
    (sa : Salt) (a : BitVec 256) (p : Place) (target : ℕ) (x : MachineState) : Prop where
  clear : AtClear (height p).value.toNat ((ownerStart v sa a p target).setPC 0x69cc) (wipe x)
  fields : ∀ k, RingFields k (wipe x)
  empty : emptyChoices (wipe x)
  high : High (initialState legacy2752 .sign input) (wipe x)

variable {input : ShrincsGolf.Input legacy2752.sizes .sign} {sa : Salt}
    {v x t : MachineState} {mark : Mark} {a : BitVec 256} {p : Place} {target : ℕ}

theorem FixedBoot.clear (boot : FixedBoot input v) (sa : Salt) (target : ℕ)
    (pick : Uniform2752.Digest.pick mark a = some p) :
    ∃ x, Synthetic input v sa a p target x := by
  let origin := ownerStart v sa a p target
  let s := origin.setPC 0x69cc
  obtain ⟨init,legal,empty⟩ := boot.primed sa target pick
  have high : High (initialState legacy2752 .sign input) v :=
    fun q lo => boot.frame q (by omega)
  have digit : (s.getByte (digitAt 45)).toNat ≤ 13 := by
    have before : FieldConstants (pay v sa a p) :=
      ((FieldConstants.initial input).keep high).keep fun q hq => pay_above v sa a p q (by omega)
    change (origin.getByte (digitAt 45)).toNat ≤ 13
    rw [MachineState.getByte,show origin = ownerStart v sa a p target from rfl,ownerStart,
      install_low _ _ _ _ _ (by decide)]
    exact RingDigits.decoder45 rfl before
  have lo : 4 ≤ (height p).value.toNat := by cases height p <;> decide
  have hi : (height p).value.toNat ≤ 6 := by cases height p <;> decide
  have entry : RingRows.Twin.Entry (height p).value.toNat s :=
    ⟨init.pc,init.stack,congrArg BitVec.toNat init.height,init.parameters.caps⟩
  have same : SameInputs s s := ⟨rfl,rfl,rfl,rfl,fun _ _ => rfl,fun _ _ => rfl⟩
  have seed : Seeded s s := fun _ _ => rfl
  obtain ⟨x,_,run,extra,_,fields,_⟩ := RingRows.Twin.clearTraced (s := s) (t := s) (fun _ => 0)
    (startPosition v sa target pick) entry entry lo hi same rfl seed seed legal digit
  refine ⟨x,wipeClear run.l hi,?_,?_,?_⟩
  · intro k m hm
    rw [(wipeInputs x).triple m (by omega)]
    exact fields k m hm
  · intro q lower upper
    rw [wipeKeep x q (by omega)]
    exact (extra q (.inr (.inr lower))).trans (empty q lower upper)
  · intro q lower
    rw [wipeKeep x q (by omega)]
    exact (extra q (.inr (.inr (by omega)))).trans
      ((install_above _ _ _ _ q (by omega)).trans
        ((decode_above v sa a p q (by omega)).trans (high q lower)))

theorem wipedTriple (kept : KeptCopy (wipe x) t) (q : Word)
    (lo : 0x44000 ≤ q.toNat) (hi : q.toNat + 16 < 0x48000) :
    Represents (Alias29.U2752.Signer.MenuChain.load t q) 0 := by
  have zero (r : Word) (a : 0x44000 ≤ r.toNat) (b : r.toNat < 0x48000) :
      t.getMem r = 0 := (kept.labels r a b).trans (wipeZero x r a b)
  have mid : (q+8).toNat = q.toNat+8 := by
    rw [BitVec.toNat_add,show (8 : Word).toNat = 8 from rfl,Nat.mod_eq_of_lt (by omega)]
  have last : (q+16).toNat = q.toNat+16 := by
    rw [BitVec.toNat_add,show (16 : Word).toNat = 16 from rfl,Nat.mod_eq_of_lt (by omega)]
  simp only [Represents,Alias29.U2752.Signer.MenuChain.load,zero q lo (by omega),zero (q+8) (by omega) (by omega),
    zero (q+16) (by omega) (by omega)] <;> rfl

theorem wipedLoads (kept : KeptCopy (wipe x) t) : LoadsAt t zeroInputs := by
  intro o b e hb he j hj
  have bounds : (Alias29.U2752.Signer.MenuMiss.row o.val b e).toNat = 0x44000 + 64*j.val := by
    rw [Alias29.U2752.Signer.MenuMiss.row,Alias29.U2752.Signer.MenuMiss.w,BitVec.toNat_ofNat,← hj,Nat.mod_eq_of_lt (by omega)]
  have second : (Alias29.U2752.Signer.MenuMiss.row o.val b e + 32).toNat = 0x44000 + 64*j.val + 32 := by
    rw [BitVec.toNat_add,bounds,show (32 : Word).toNat = 32 from rfl,Nat.mod_eq_of_lt (by omega)]
  exact ⟨wipedTriple kept _ (by omega) (by omega),wipedTriple kept _ (by omega) (by omega)⟩

theorem Synthetic.seekWithLocalFacts (start : Synthetic input v sa a p target x)
    (init : Primed p a sa ((ownerStart v sa a p target).setPC 0x69cc)) (h : Hash) :
    ∃ t n, SearchStart (height p) ((ownerStart v sa a p target).setPC 0x69cc) t ∧
      InstalledCut (height p) t ∧ (∀ k, RingFields k t) ∧ emptyChoices t ∧
      High (initialState legacy2752 .sign input) t ∧ LoadsAt t zeroInputs ∧
      Prefix image h ownerStop (wipe x) t n ∧ n ≤ 28099 ∧ FreshCounters t ∧
      Stores.Owner.LogRows.JoinHeaders.Installed (height p) t ∧
      (∀ i, i < 8 * (height p).count →
        Signer.MenuChain.load t (Row2.dst .labels i) = Signer.MenuChain.zero) := by
  obtain ⟨u,charge,seek,kept,frame,inst,fresh,headers⟩ :=
    seekInstalledWithHeaders (d := height p) h init.parameters start.clear
  obtain ⟨n,path,bound⟩ := charge.prefixRun
  refine ⟨u,n,seek,inst,?_,?_,?_,wipedLoads kept,path,by omega,fresh,headers,?_⟩
  · intro k m hm
    rw [kept.inputs.triple m (by omega)]
    exact start.fields k m hm
  · intro q lower upper
    exact (frame q (.inr (.inr lower))).trans (start.empty q lower upper)
  · intro q lower
    exact (frame q (.inr (.inr (by omega)))).trans (start.high q lower)

  · intro i hi
    have cap : (height p).count ≤ 64 := by cases height p <;> decide
    have lane (k : Word) (hk : Row2.Lane k) : u.getMem (Row2.dst .labels i+k) = 0 := by
      have eq := Row2.dst_nat (m := .labels) (i := i) (by omega) hk
      change (Row2.dst .labels i+k).toNat = 0x44000 + 32*i + k.toNat at eq
      have := hk.bounds
      have lo : 0x44000 ≤ (Row2.dst .labels i+k).toNat := by omega
      have up : (Row2.dst .labels i+k).toNat < 0x48000 := by omega
      exact (kept.labels _ lo up).trans (wipeZero x _ lo up)
    have first : u.getMem (Row2.dst .labels i) = 0 := by simpa using lane 0 (.inl rfl)
    unfold Signer.MenuChain.load Signer.MenuChain.zero
    rw [first,lane 8 (.inr (.inl rfl)),lane 16 (.inr (.inr rfl))]

theorem Synthetic.seek (start : Synthetic input v sa a p target x)
    (init : Primed p a sa ((ownerStart v sa a p target).setPC 0x69cc)) (h : Hash) :
    ∃ t n, SearchStart (height p) ((ownerStart v sa a p target).setPC 0x69cc) t ∧
      InstalledCut (height p) t ∧ (∀ k, RingFields k t) ∧ emptyChoices t ∧
      High (initialState legacy2752 .sign input) t ∧ LoadsAt t zeroInputs ∧
      Prefix image h ownerStop (wipe x) t n ∧ n ≤ 28099 := by
  obtain ⟨t,n,seek,inst,ring,empty,high,loads,path,bound,_,_,_⟩ :=
    start.seekWithLocalFacts init h
  exact ⟨t,n,seek,inst,ring,empty,high,loads,path,bound⟩

#print axioms FixedBoot.clear
#print axioms wipedTriple
#print axioms wipedLoads
#print axioms Synthetic.seekWithLocalFacts
#print axioms Synthetic.seek
end Alias29.U2752.SignerLog.Scan.TargetStages.Isolated
