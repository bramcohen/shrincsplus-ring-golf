import SignFirstScan
import SignSaveTop
import SignTopTokens
import SignCounts2752

/-! The selected HT3 return through both count tables. The projected
mark comes from the actual words in the two source records. -/
namespace Alias29.U2752.Signer.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest Alias29.SignRetry
open Alias29.Images.FieldTree (Node)
open PaidSign (Piece count)
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark Place)
open Uniform2754.Calls.Digest (Stage)
set_option autoImplicit false
set_option maxRecDepth 6800
set_option maxHeartbeats 1200000
attribute [local irreducible] SaltWire.index SaltWire.hide

variable {entry s t : MachineState} {h : Hash} {mark : Mark}

def chosenPair (s : MachineState) : Node × Node :=
  (TopTokens.child (s.getMem (s.getReg .x17)) (s.getMem (s.getReg .x17 + 8)),
   TopTokens.child (s.getMem (s.getReg .x18)) (s.getMem (s.getReg .x18 + 8)))

/-- Data needed only when the top tree reports success. Addresses
are obtained by following the selected records in the tree's memory.
The count workspace is still zero from the loader. -/
structure Chosen (entry : MachineState) (mark : Mark) (s : MachineState) : Prop where
  state : s.getReg .x2 = 0x18d0
  bounds : ∀ i, 2 ≤ i → i < 824 → SaveTop.Source (SaveTop.source s i)
  selected : TopTokens.mark (chosenPair s) = mark
  frame : ∀ a, StartupWord a ∨ (0x10000 ≤ a.toNat ∧ a.toNat < 0x40000) →
    s.getMem a = entry.getMem a

private theorem initial_empty (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (a : Word) (lo : 0x10000 ≤ a.toNat) (hi : a.toNat < 0x40000) :
    (initialState legacy2752 .sign input).getMem a = 0 := by
  have base : dataBase (legacy2752.image .sign) = 0xff6000 := base_eq
  have len : (legacy2752.image .sign).data.length = 40960 := data_length
  exact initialState_sign_getMem_zero legacy2752 input a rfl rfl (by omega)
    (by rw [base]; omega) (by rw [base,len]; decide)

private theorem disjoint {a : Word} (hp : StartupWord a) :
    (a.toNat < 0x10000 ∨ 0x58000 ≤ a.toNat) ∧
    (a.toNat < 4992 ∨ 5040 ≤ a.toNat) := by
  rcases hp with h | h | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · unfold Bitmap.Region at h
    omega
  · omega

/-- Each retained record occupies three words inside the heap frame.
The token and table calls do not modify any of them. -/
theorem saved_preserve {src : Nat → Word} {u : MachineState} {i : Nat}
    (lo : 2 ≤ i) (hi : i < 824) (saved : SaveTop.Saved s t src i)
    (frame : ∀ a : Word, 0x50040 ≤ a.toNat → a.toNat < 0x56700 →
      u.getMem a = t.getMem a) : SaveTop.Saved s u src i := by
  have b := SaveTop.slot_nat hi
  have high : u.getMem (SaveTop.slot i + 8) = t.getMem (SaveTop.slot i + 8) := by
    apply frame <;> rw [BitVec.toNat_add,show (8:Word).toNat = 8 from rfl] <;> omega
  have last : u.getMem (SaveTop.slot i + 16) = t.getMem (SaveTop.slot i + 16) := by
    apply frame <;> rw [BitVec.toNat_add,show (16:Word).toNat = 16 from rfl] <;> omega
  exact ⟨(frame _ (by omega) (by omega)).trans saved.low, high.trans saved.high,
    fun h => by rw [last]; exact saved.links h, fun h => last.trans (saved.leaf h)⟩

/-- Complete path from the selected branch destination to the return
of the second count call. Keep both tables and the zero
padding used to narrow the row for HT3, and the relocated heap. -/
theorem Chosen.run_counts_high {input : ShrincsGolf.Input legacy2752.sizes .sign}
    (d : Chosen (initialState legacy2752 .sign input) mark s) :
    ∃ u j c, j ≤ 51860 ∧ c ≤ 51878 ∧ Steps image (s.setPC 0x1018) j c u ∧
      (∃ start, Counts.Done start u) ∧
      (∀ i, 2 ≤ i → i < 824 → SaveTop.Saved (s.setPC 0x1018) u (SaveTop.source s) i) ∧
      Counted (initialState legacy2752 .sign input) mark u ∧
      ∀ a : Word, 0x58000 ≤ a.toNat → u.getMem a = s.getMem a := by
  have tree := SaveTop.selected d.bounds
  have tree' : SaveTop.Selected (s.setPC 0x1018) (SaveTop.source s) :=
    ⟨tree.left,tree.right,tree.valid,tree.children⟩
  obtain ⟨t,copy,done⟩ := SaveTop.run rfl tree'
  obtain ⟨v,j,c,hj,hc,splitRun,splitDone⟩ :=
    TopTokens.run done.pc (done.state.trans d.state) done.base
  have same : TopTokens.pair t = chosenPair s := by
    obtain ⟨l,r,a,b⟩ := done.pair
    unfold TopTokens.pair
    rw [l,r,a,b,← tree.left,← tree.right]
    rfl
  have x2 : v.getReg .x2 = 0x18d0 :=
    (splitDone.regs _ (by decide)).trans (done.state.trans d.state)
  have empty (a : Word) (lo : 0x10000 ≤ a.toNat) (hi : a.toNat < 0x40000) :
      v.getMem a = 0 := by
    rw [splitDone.frame a (by omega),done.frame a (by omega)]
    exact (d.frame a (.inr ⟨lo,hi⟩)).trans (initial_empty input a lo hi)
  obtain ⟨u,j',c',hj',hc',build,out⟩ := Counts.run splitDone.pc empty
  refine ⟨_,_,_,?_,?_,(copy.trans splitRun).trans build,⟨_,out⟩,?_,⟨out.pc,
    (out.regs _ (by decide)).trans x2,?_,?_⟩,?_⟩
  · omega
  · omega
  · intro i lo hi
    apply saved_preserve lo hi (done.saved i lo hi)
    intro a ha _
    exact (out.frame a (by omega)).trans (splitDone.frame a (by omega))
  · intro a ha
    obtain ⟨outside,away⟩ := disjoint ha
    rw [out.frame _ (by omega),splitDone.frame _ away,done.frame _ (by omega)]
    exact d.frame _ (.inl ha)
  · intro x
    rw [out.frame _ (by split <;> decide), ← d.selected, ← same]
    exact splitDone.stored.tokens x
  · intro a ha
    exact (out.frame a (by omega)).trans
      ((splitDone.frame a (by omega)).trans (done.frame a (by omega)))

theorem Chosen.run_counts {input : ShrincsGolf.Input legacy2752.sizes .sign}
    (d : Chosen (initialState legacy2752 .sign input) mark s) :
    ∃ u j c, j ≤ 51860 ∧ c ≤ 51878 ∧ Steps image (s.setPC 0x1018) j c u ∧
      (∃ start, Counts.Done start u) ∧
      (∀ i, 2 ≤ i → i < 824 → SaveTop.Saved (s.setPC 0x1018) u (SaveTop.source s) i) ∧
      Counted (initialState legacy2752 .sign input) mark u := by
  obtain ⟨u,j,c,hj,hc,run,counts,saved,counted,_⟩ := d.run_counts_high
  exact ⟨u,j,c,hj,hc,run,counts,saved,counted⟩

/-- Complete path from the selected branch destination to the return
of the second count call. Keep the width-54 count table as well as the scan inputs. -/
theorem Chosen.run_table {input : ShrincsGolf.Input legacy2752.sizes .sign}
    (d : Chosen (initialState legacy2752 .sign input) mark s) :
    ∃ u j c, j ≤ 51860 ∧ c ≤ 51878 ∧ Steps image (s.setPC 0x1018) j c u ∧
      Alias29.Images.Dp.DpInMem u 0x28000 54 435 ∧
      Counted (initialState legacy2752 .sign input) mark u := by
  obtain ⟨u,j,c,hj,hc,r,⟨_,done⟩,_,counted⟩ := d.run_counts
  exact ⟨u,j,c,hj,hc,r,done.ht0,counted⟩

/-- Complete path from the selected branch destination to the return
of the second count call. No query occurs in this interval. -/
theorem Chosen.run {input : ShrincsGolf.Input legacy2752.sizes .sign}
    (d : Chosen (initialState legacy2752 .sign input) mark s) :
    ∃ u j c, j ≤ 51860 ∧ c ≤ 51878 ∧ Steps image (s.setPC 0x1018) j c u ∧
      Counted (initialState legacy2752 .sign input) mark u := by
  obtain ⟨u,j,c,hj,hc,r,_,counted⟩ := d.run_table
  exact ⟨u,j,c,hj,hc,r,counted⟩

#print axioms saved_preserve
#print axioms Chosen.run_counts
#print axioms Chosen.run_table
#print axioms Chosen.run

/-- From the selected branch to the first scan, including narrowing,
seed hashing and the header reload. The resource bounds include the
HASH instruction, and all fuel remaining at scan entry is arbitrary. -/
theorem Chosen.execute {input : ShrincsGolf.Input legacy2752.sizes .sign}
    (d : Chosen (initialState legacy2752 .sign input) mark s) (h : Hash) :
    let z := initialState legacy2752 .sign input
    ∃ v j c, j ≤ 55507 ∧ c ≤ 55654 ∧
      Live z h mark (savedHistory z h) (2^25) 26 ([],fun _ => 0) v ∧
      ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel + j) (s.setPC 0x1018)) =
        (evalWithAnswerFn h (Riscv.execute image fuel v)).charge c 1 := by
  obtain ⟨u,j,c,hj,hc,run,counted⟩ := d.run
  obtain ⟨v,live,cost⟩ := counted.execute (BeforeSeed.initial input) h
  refine ⟨v,3647+j,c+3776,by omega,by omega,live,fun fuel => ?_⟩
  rw [← Nat.add_assoc,run.execute,evalWithAnswerFn_map,cost,charge_charge]

#print axioms Chosen.execute


/-- Specialize the full pointwise bound to the two remaining machine
segments, the top tree and the admitted visits. A miss in the tree
has no selected-node obligations. -/
theorem Chosen.cost {Out : Type} {T : Tariff}
    {visit : SaltWire.Salt → BitVec 256 → Place → OracleComp HashSpec (Stage ⊕ Out)}
    {blocks : Nat}
    (sk : SecretKey) (m : Message) (h : Hash) (fee : T.skip = 1)
    (tree : let z := initialState legacy2752 .sign (sk,m)
            ∀ u, Entry.Invocation sk m z u →
              Piece image h (fun t => t.pc = 0x1010 ∧ (t.getReg .x10 ≠ 0 → Chosen z mark t))
                u blocks)
    (fits : blocks + 1 ≤ T.setup)
    (paid : let z := initialState legacy2752 .sign (sk,m)
            PaidOnly z h mark (savedHistory z h) (bridge2 T mark visit m z (SaltWire.hide z h))) :
    let z := initialState legacy2752 .sign (sk,m)
    (evalWithAnswerFn h (legacy2752.run .sign (sk,m))).compressions ≤
      count z h (2^25) 26 (bridge2 T mark visit m z (SaltWire.hide z h)) := by
  apply Counted.cost sk m h fee tree _ fits paid
  intro t _ _ chosen
  obtain ⟨u,j,c,_,_,run,ok⟩ := chosen.run
  exact ⟨_, .steps run (.next ok)⟩

#print axioms Chosen.cost
end Alias29.U2752.Signer.Scan
