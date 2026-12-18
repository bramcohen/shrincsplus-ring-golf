import Alias29PreWork
namespace Alias29.Images.FieldTree.Pre
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Digest Loop Retry Sr
set_option maxRecDepth 4600
set_option maxHeartbeats 160000
noncomputable section

def field (i : Nat) (v : Word) :=
  ∀ j : Fin 8, (ro[i+j.val]?).getD 0 = v.extractLsb' (8*j.val) 8

theorem metaWord {s : MachineState} (h : At s 16775792 ro) (i : Nat)
    (hi : i ≤ 1416) (hal : i%8 = 0) (v : Word) (e : field i v) :
    s.getMem (BitVec.ofNat 64 RODATA_LO + BitVec.ofNat 64 i) = v := by
  rw [←BitVec.ofNat_add]
  unfold RODATA_LO
  refine word64 _ _ _ (by omega) (by omega) ?_
  intro j hj
  have b : i+j < ro.length := by rw [ro,unpack_len];omega
  rw [Nat.add_assoc,h _ b]
  have f := e ⟨j,hj⟩
  simp only [List.getElem?_eq_getElem b,Option.getD_some] at f
  exact f

theorem metadata {s : MachineState} (h : At s 16736256 signData) : MetaV s (BitVec.ofNat 64 RODATA_LO) 0 := by
  have a := roAt h
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact metaWord a 0 (by decide) (by decide) 9 (by unfold field;decide +kernel)
  · exact metaWord a 8 (by decide) (by decide) 512 (by unfold field;decide +kernel)
  · exact metaWord a 24 (by decide) (by decide) 21 (by unfold field;decide +kernel)
  · exact metaWord a 32 (by decide) (by decide) 54 (by unfold field;decide +kernel)
  · exact metaWord a 48 (by decide) (by decide) 54398 (by unfold field;decide +kernel)
  · exact metaWord a 56 (by decide) (by decide) 722181 (by unfold field;decide +kernel)

def position (x : Accepted) :=
  let p := Fields.coord x
  p.1.val + p.2.1.val*2^9 + p.2.2.1.val*2^19 + p.2.2.2.val*2^28
def first (x : Accepted) := (Fields.coord x).1.val

theorem valid (x : Accepted) : position x < 2^40 ∧ first x < 512 := by
  unfold position first
  dsimp only
  generalize Fields.coord x = p
  have a : p.1.val < 512 := p.1.isLt
  have b : p.2.1.val < 992 := p.2.1.isLt
  have c : p.2.2.1.val < 512 := p.2.2.1.isLt
  have d : p.2.2.2.val < 412 := p.2.2.2.isLt
  omega

theorem pack (p : Digest.Place) :
    (BitVec.ofNat 64 p.1.val ||| (BitVec.ofNat 64 p.2.1.val <<< (9 : Nat)) |||
     (BitVec.ofNat 64 p.2.2.1.val <<< (19 : Nat)) ||| (BitVec.ofNat 64 p.2.2.2.val <<< (28 : Nat))) =
    BitVec.ofNat 64 (p.1.val + p.2.1.val*2^9 + p.2.2.1.val*2^19 + p.2.2.2.val*2^28) := by
  have a : p.1.val < 512 := p.1.isLt
  have b : p.2.1.val < 992 := p.2.1.isLt
  have c : p.2.2.1.val < 512 := p.2.2.1.isLt
  have d : p.2.2.2.val < 412 := p.2.2.2.isLt
  rw [bv_or_shift_eq_add (by omega) (by decide) (by omega),bv_or_shift_eq_add (by omega) (by decide) (by omega),
      bv_or_shift_eq_add (by omega) (by decide) (by omega)]

theorem lowWords {s t : MachineState} {x : Accepted} (src : Caller.Signed s t x) :
    t.getMem 4320#64 = BitVec.ofNat 64 (position x) ∧
    t.getMem 4328#64 = BitVec.ofNat 64 (first x) := by
  unfold MachineState.getMem
  rw [src.2.2.2.2.2.2]
  exact ⟨pack (Fields.coord x),rfl⟩

def Inputs (seed : BitVec 128) (u : MachineState) : Prop :=
  SkSeedInMem u seed ∧ StackMS u 320 ∧ (u.getReg .x2).toNat ≤ RO_MS

theorem start {s n k i x t q P} {seed : BitVec 128} (h : Start P q s n k i x t)
    (g : ∀ u, P u → Inputs seed u) :
    SimRun Sign.image (st240 t) (Work seed (position x) (first x)) 269000
      (Prepared (st240 t) (position x) (first x)) := by
  obtain ⟨u,z,a,b,c,_⟩ := h.source
  obtain ⟨sd,sp,r⟩ := g u a
  have stable := c.2.2.2.2.1.trans b.2.2.1
  have st : (st240 t).getReg .x2 = u.getReg .x2 := congrArg Prod.fst stable
  have data : At (st240 t) 16736256 signData := by
    apply Caller.High.keep (s:=t) (n:=0) _ h.state.data (by decide) (by rw [signLength];decide)
    exact fun _ _ => rfl
  obtain ⟨l,w⟩ := lowWords c
  have sd' : SkSeedInMem (st240 t) seed := by
    have eq (a : Word) (ha : a.toNat < 4096) : (st240 t).getMem a = u.getMem a :=
      (c.2.2.2.2.2.1 a (.inl ha)).trans (b.2.1 a ha)
    exact ⟨(eq _ (by decide)).trans sd.1,(eq _ (by decide)).trans sd.2⟩
  exact work rfl (metadata data) l w (valid x).1 (valid x).2 sd'
    (by unfold StackMS;rw [st];exact sp) (by rw [st];exact r)

#print axioms start
end
end Alias29.Images.FieldTree.Pre
