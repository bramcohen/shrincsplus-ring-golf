import HT3LaunchCompare2752
import HT3LaunchVisits2752
import HT3LaunchTable2752

/-! Execute a matched insertion with the fixed answer already used
at both tips. The twin scan is empty on the first parent record. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode Runs)
open TopCombine (loc)
open TopHash (slot pairWords packet PairReady)
open LeafAll (caller)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000

variable {m : Mode} {s t u : MachineState} {p : Nat}

def parentAnswer (h : Hash) (s : MachineState) := h (packet (pairWords s))

theorem FirstPair.insert (r : FirstPair m s t) (ports : PairReady t)
    (space : Matched.Table t 0 p) (h : Hash) :
    ∃ u k, Runs m h t u (43+k) (190+k) 1 ∧ k ≤ 8 ∧
      u.pc = loc (caller m) 159 ∧
      Matched.Inserted (caller m) t u (parentAnswer h t) 0 p := by
  have code : Matched.Blocks m.image (caller m) := by
    cases m with
    | keygen => exact Matched.keygen
    | sign => exact Matched.signer
  have here : t.pc = loc (caller m) 206 + 136 := by
    rw [r.pc]; cases m <;> rfl
  have sim := ports.saved code.hash here space.space space.fit space.modEq
  obtain ⟨v,path,atScan,saved⟩ := TreeLeaf.fixed_prefix (cost := ⟨43,190,1,1⟩)
    (P := fun v a => v.pc = loc (caller m) 206 + 308 ∧
      TopHash.Saved t v a (t.getReg .x17) (t.getReg .x18) p)
    (sim.conseq le_rfl (fun _ _ _ q _ => ⟨⟨q.1,q.2.1⟩,q.2.2⟩)) h
  have run : Runs m h t v 43 190 1 := path
  have fresh : Matched.Fresh t v (parentAnswer h t) 0 p := Matched.fresh space saved
  have pc : v.pc = loc (caller m) 283 := by
    rw [atScan]; cases m <;> rfl
  obtain ⟨u,k,steps,le,done⟩ := fresh.layout.run code.twins pc
  have out := Matched.insert space fresh done
  refine ⟨u,k,LeafAll.join run (LeafAll.steps steps),le,?_,out⟩
  rw [out.pc,r.mode,Matched.destination,if_pos rfl]

theorem FirstPair.marks {a : BitVec 256} (r : FirstPair m s t)
    (out : Matched.Inserted (caller m) t u a 0 p)
    (room : (slot t).toNat + 32 ≤ 0x830000) :
    ∀ q, Retained.Bank q → u.getMem q = t.getMem q := by
  obtain ⟨v,fresh,done⟩ := out.scan
  obtain ⟨z,scan,_,kept⟩ := done.scan
  obtain ⟨w,parsed,pos,entry⟩ := fresh.saved
  rcases scan with ⟨_,_,same⟩ | ⟨i,hi,_⟩
  · intro q bank
    have high := bank.1
    have ne : q ≠ v.getReg .x4 := by
      rw [fresh.frame,r.frame]
      rintro rfl
      exact absurd high (by decide)
    rw [kept q ne,same,entry.mem _ (.inr (by rw [pos]; omega)),
      parsed.mem _ (.inr (by omega))]
  · omega

/-- The earlier pair and the inserted record belong to the same run. -/
structure FirstInsertion (m : Mode) (h : Hash) (s u : MachineState) : Prop where
  pc : u.pc = loc (caller m) 159
  trace : ∃ t k l, Runs m h s t (105+k) (252+k) 1 ∧ k ≤ 14 ∧ FirstPair m s t ∧
    Runs m h t u (43+l) (190+l) 1 ∧ l ≤ 8 ∧
    Matched.Inserted (caller m) t u (parentAnswer h t) 0 1
  marks : ∀ q, Retained.Bank q → u.getMem q = s.getMem q

theorem Loaded.first_insert {h : Hash} {seed : BitVec 128} {ra sp : Word}
    (r : Loaded m h seed ra sp s) :
    ∃ u k, Runs m h s u (148+k) (442+k) 2 ∧ k ≤ 22 ∧ FirstInsertion m h s u := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,parent⟩ := r.trace
  obtain ⟨t,i,front,hi,pair,ports,space,room⟩ := r.first_table parent.start
  obtain ⟨u,j,path,hj,pc,inserted⟩ := pair.insert ports space h
  refine ⟨u,i+j,LeafAll.price_eq (LeafAll.join front path) (by omega) (by omega) rfl,
    by omega,pc,⟨t,i,j,front,hi,pair,path,hj,inserted⟩,?_⟩
  intro q bank
  exact (pair.marks inserted room q bank).trans (pair.keep q (le_trans (by decide) bank.1))

theorem keygen_insert (sk : SecretKey) (h : Hash) :
    let s := initialState images2752 .keygen sk
    ∃ t u i j, Runs .keygen h s u i j 380726 ∧ i ≤ 29276647 ∧ j ≤ 87097117 ∧
      Loaded .keygen h (sk.extractLsb' 128 128) 0x1020
        (BitVec.ofNat 64 (dataBase Keygen.Image2752.image)) t ∧ FirstInsertion .keygen h t u := by
  obtain ⟨t,i,j,front,hi,hj,loaded⟩ := keygen Signer.image Verifier.image sk h
  obtain ⟨u,k,path,le,out⟩ := loaded.first_insert
  exact ⟨t,u,_,_,LeafAll.join front path,by omega,by omega,loaded,out⟩

theorem signer_insert (sk : SecretKey) (msg : Message) (h : Hash) :
    let s := initialState legacy2752 .sign (sk,msg)
    ∃ t u i j, Runs .sign h s u i j 380726 ∧ i ≤ 31226639 ∧ j ≤ 89048345 ∧
      First sk h t ∧ FirstInsertion .sign h t u ∧ Retained.Range h s u 0 389340 i := by
  obtain ⟨t,i,j,front,hi,hj,loaded,marks⟩ := loaded_signer_retained sk msg h
  obtain ⟨u,k,path,le,out⟩ := Loaded.first_insert loaded
  exact ⟨t,u,_,_,LeafAll.join front path,by omega,by omega,loaded,out,
    marks.trans (Retained.skip ⟨_,2,path⟩ marks.bound out.marks)⟩

#print axioms FirstPair.insert
#print axioms Loaded.first_insert
#print axioms keygen_insert
#print axioms signer_insert
#print axioms FirstPair.marks
end Alias29.U2752.HT3.Launch
