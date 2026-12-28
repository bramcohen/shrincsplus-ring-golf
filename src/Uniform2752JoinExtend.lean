import Uniform2752JoinWrite

/-! A clean insertion preserves all old records, including their label
and TWIN doublewords. The generic Inserted.mem also allows a write
to an old TWIN, so we use the no-hit branch of the scan itself. -/

namespace Alias29.U2752.JoinExtend
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek (loc)
open TopHash HT3.Matched
open OwnerMatched (Site request origin Inserted)
open TopTwins (charge)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1700000

variable {s u t : MachineState} {b : Word} {i n m : Nat} {a : BitVec 256}

def Kept (s t : MachineState) :=
  ∀ z : Word, z.toNat < 0x2000 ∨ 0x2060 ≤ z.toNat → z ≠ s.getReg .x4 →
    (z.toNat < (slot s).toNat ∨ (slot s).toNat+32 ≤ z.toNat) →
    t.getMem z = s.getMem z

theorem preserve (h : Table s n m) (f : Fresh s u a n m)
    (endScan : OwnerMatched.Scanned b i u t n)
    (clear : ∀ j < n, ¬ equal s a j) : Kept s t := by
  obtain ⟨v,parsed,pos,entry⟩ := f.saved
  obtain ⟨w,result,_,rest⟩ := endScan.scan
  rcases result with ⟨_,_,same⟩ | ⟨j,hj,_,hit,_⟩
  · intro z away node outside
    rw [rest z (by rwa [f.frame]),same,entry.mem _ (by rw [pos]; exact outside),
      parsed.mem _ away]
  · exact False.elim (clear j hj ((f.twin h hj).mp hit))

theorem old_cell (h : Table s n m) (keep : Kept s t) {j : Nat} (hj : j < n)
    (off : Word) (small : off.toNat < 32) :
    t.getMem (old s j + off) = s.getMem (old s j + off) := by
  have address := h.old hj
  have count := h.count
  have before := h.before
  have upper := h.space.dest.hi
  have lo := h.space.nodeFrame.lo
  have bound : MEMORY_BYTES < 2^64 := by decide
  have pos : (old s j + off).toNat = (old s j).toNat + off.toNat :=
    BitVec.toNat_add_of_lt (by omega)
  apply keep _ (.inr (by omega)) _ (.inl (by omega))
  intro eq
  rw [eq] at pos
  omega

theorem fixed (q : Hash) (site : Site b i) (pc : s.pc = loc b i)
    (pair : PairReady s) (h : Table s n m)
    (clear : ∀ j < n, ¬ equal s (q (request s)) j) :
    ∃ t k, k ≤ 7*n+2 ∧ FixedSegment Signer.image q (Eq t) s 1
      (60 + (k+charge (s.getReg .x7))) ∧
      Inserted b i s t (q (request s)) n m ∧ Kept s t := by
  have call := pair.call_shared site.pair (pc.trans OwnerMatched.at_entry.symm)
  obtain ⟨u,run,next,f,r⟩ := OwnerMatched.reply site pc pair h (q (request s))
  obtain ⟨t,k,steps,bound,finish⟩ := OwnerMatched.scan site next f.layout
  rw [f.mode] at steps
  have one : (hashInput (pairState s (origin b i))).blocks = 1 := by rw [call.input]; rfl
  have tail : FixedSegment Signer.image q (Eq t) (pairState s (origin b i)) 1
      (47+(k+charge (s.getReg .x7))+0) := by
    rw [← one,← Nat.add_zero (hashInput (pairState s (origin b i))).blocks]
    refine .hash call.op call.ports.mode call.valid ?_
    rw [call.input]
    exact .steps (run.trans steps) (.next rfl)
  refine ⟨t,k,bound,?_,OwnerMatched.insert h f r finish,preserve h f finish clear⟩
  rw [show 60+(k+charge (s.getReg .x7)) = 13+(47+(k+charge (s.getReg .x7))+0) by omega]
  exact .steps call.prep tail

open Uniform2752.JoinProducer Uniform2752.JoinPackets Uniform2752.JoinClean
open Uniform2752.JoinHeap
open JoinWrite (At table)
open LowerSeek (matchedIndex)

def Records (s : MachineState) (read : Body → Value) (A : List Body) : Prop :=
  ∀ j (hj : j < A.length), At s (old s j) (read A[j]) ∧
    extractWord32 (s.getMem (old s j+24)) 1 = 0

theorem extend {read : Body → Value} {A : List Body} {x : Body}
    (h : Table s A.length m) (keep : Kept s t) (same : start t = start s)
    (prior : Records s read A) (v : At t (slot s) (read x))
    (clear : extractWord32 (t.getMem (slot s+24)) 1 = 0) :
    Records t read (A ++ [x]) := by
  intro j hj
  have addr : old t j = old s j := by rw [old,same]; rfl
  rw [addr]
  by_cases lt : j < A.length
  · rw [List.getElem_append_left lt]
    have lo := old_cell h keep lt 0#64 (by decide)
    rw [BitVec.add_zero] at lo
    rw [At,lo,old_cell h keep lt 8 (by decide),old_cell h keep lt 24 (by decide)]
    exact prior j lt
  · simp only [List.length_append,List.length_singleton] at hj
    have last : j = A.length := by omega
    have endSlot : old s j = slot s := by
      apply BitVec.eq_of_toNat_eq
      have count := h.count
      have upper := h.space.dest.hi
      have bound : MEMORY_BYTES < 2^64 := by decide
      rw [old,BitVec.toNat_add,BitVec.toNat_ofNat]
      omega
    rw [endSlot,List.getElem_append_right (Nat.le_of_not_lt lt)]
    simpa only [List.getElem_cons_zero,Nat.sub_self,last] using And.intro v clear

theorem run (q : Hash) (f : Tree.Prepare) {T : Tree} {x y : Value} {j : Nat}
    (site : LowerSeek.Site b) (pc : s.pc = loc b (matchedIndex b)) (pair : PairReady s)
    (hj : j < leaves T.layer)
    (head : TopHash.header s = BitVec.ofNat 64 (Uniform2752.JoinPackets.header (T.producer j) (pack x y)))
    (tree : s.getMem 0x2008 = (T.producer j).tree)
    (l : At s (s.getReg .x17) x) (r : At s (s.getReg .x18) y)
    (A : List Body) (h : Table s A.length m)
    (prior : Records s ((scan T f).read (table q) j) A)
    (unique : ((A ++ [pack x y]).map ((scan T f).read (table q) j)).Nodup) :
    ∃ t k, k ≤ 7*A.length+2 ∧ FixedSegment Signer.image q (Eq t) s 1
      (60 + (k+charge (s.getReg .x7))) ∧
      Inserted b (matchedIndex b) s t (q (request s)) A.length m ∧ Kept s t ∧
      Records t ((scan T f).read (table q) j) (A ++ [pack x y]) ∧
      t.getReg .x26 = s.getReg .x26 := by
  have ans : decode T j (q (request s)) = (scan T f).read (table q) j (pack x y) :=
    Uniform2752.JoinWords.decoded T f (fun z => q z) j x y _ (JoinWrite.packet_eq head tree l r)
  have no : ∀ k < A.length, ¬ equal s (q (request s)) k := by
    intro k hk hit
    apply Uniform2752.JoinWords.fresh unique k hk
    apply node_inj
    have e := (prior k hk).1
    unfold At at e
    rw [← ans,JoinWrite.encoded hj,e,hit.1,hit.2]
  obtain ⟨t,k,bound,path,ins,keep⟩ := fixed q (.lower site) pc pair h no
  have clean := JoinWrite.clear hj (fun k hk => (prior k hk).1) ans unique ins.twins
  have v := (JoinWrite.stored hj ins.record).1
  rw [ans] at v
  exact ⟨t,k,bound,path,ins,keep,extend h keep ins.startEq prior v clean.2,clean.1⟩

#print axioms preserve
#print axioms extend
#print axioms run
end Alias29.U2752.JoinExtend
