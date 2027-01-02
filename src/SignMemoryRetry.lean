import SignHistoryRetry

/-! Preserve additional scan invariants through the bitmap stores and
retry. A caller identifies the exact words supporting its predicate. -/
namespace Alias29.U2752.Signer.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest Alias29.SignRetry
open PaidSign (Piece)
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark Place)
open Uniform2754.Calls.Digest (Stage)
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 1100000
attribute [local irreducible] SaltWire.index SaltWire.hide

abbrev Projection := ({p : Word // Outside p} → Word) → Prop

def Retained (a : Word) : Prop :=
  (0x10000 ≤ a.toNat ∧ a.toNat < 0x58000) ∨ 0xff6000 ≤ a.toNat

theorem Retained.outside {a : Word} (ha : Retained a) : Outside a := by
  unfold Retained at ha
  exact ⟨by rintro rfl; exact absurd ha (by decide),
    by rintro rfl; exact absurd ha (by decide), .inr (by omega)⟩

structure Stable (P : Projection) (A : Word → Prop) : Prop where
  bounds : ∀ a, A a → Retained a
  keep : ∀ (m m' : {p : Word // Outside p} → Word), P m →
    (∀ a : {p : Word // Outside p}, A a.val → m' a = m a) → P m'

variable {entry s t : MachineState} {h : Hash} {mark : Mark}
  {n k : Nat} {st : St} {p : Place} {f : Stage}
  {P Q : Projection} {A B : Word → Prop}

theorem Stable.and (a : Stable P A) (b : Stable Q B) :
    Stable (fun m => P m ∧ Q m) (fun x => A x ∨ B x) := by
  refine ⟨fun x h => h.elim (a.bounds x) (b.bounds x),?_⟩
  intro m m' old frame
  exact ⟨a.keep _ _ old.1 (fun x hx => frame x (.inl hx)),
    b.keep _ _ old.2 (fun x hx => frame x (.inr hx))⟩

def withMemory (entry : MachineState) (h : Hash) (P : Projection) : Invariant :=
  fun fs m => savedHistory entry h fs m ∧ P m

theorem records_withMemory (entry : MachineState) (h : Hash) (P : Projection) :
    Records (withMemory entry h P) :=
  fun fs s d => records_saved entry h fs s d.1

theorem Live.add_memory (live : Live entry h mark (savedHistory entry h) n k st s)
    (extra : P (Bitmap.mem s)) : Live entry h mark (withMemory entry h P) n k st s :=
  ⟨live.fuel,live.slot,live.paid,live.length,live.tape,live.ready,live.target,live.tables,extra⟩

theorem Live.project (live : Live entry h mark (withMemory entry h P) n k st s)
    (imp : ∀ m, P m → Q m) : Live entry h mark (withMemory entry h Q) n k st s :=
  ⟨live.fuel,live.slot,live.paid,live.length,live.tape,live.ready,live.target,
    live.tables.1,imp _ live.tables.2⟩

/-- A failed visit supplies the frame on its supporting addresses before
the history writes. Those writes and the retry path preserve the predicate. -/
theorem Live.failed_memory (live : Live entry h mark (withMemory entry h P) (n+1) (k+1) st s)
    (stable : Stable P A) (site : FailureAt t p f) (base : t.getReg .x2 = 0x18d0)
    (paid : (t.getMem 0x18d8).toNat + k = 26)
    (ix : 0 < k → t.getMem 0x18d0 = BitVec.ofNat 64 (2^25 - n))
    (keep : ∀ a, RetryWord a ∨ Bitmap.Region a ∨ A a → t.getMem a = s.getMem a) :
    let a := h (SaltWire.index entry h (2^25 - (n+1)))
    let next : St := ((p,f)::st.1, Function.update st.2 (Refresh.pos (2^25) n) a)
    Piece image h (after entry h mark (withMemory entry h P) n k (.retry next)) t 0 := by
  intro a next
  obtain ⟨saved,bitmap⟩ := saved_iff.mp live.tables.1
  have old := Bitmap.preserve (t := t) bitmap (fun b hb => keep b (.inr (.inl hb)))
  obtain ⟨j,u,r,w⟩ := site.run base old
  have paid' : (u.getMem 0x18d8).toNat + k = 26 := by
    rw [w.frame _ (by unfold Bitmap.Region; decide)]
    exact paid
  have ix' : 0 < k → u.getMem 0x18d0 = BitVec.ofNat 64 (2^25 - n) := by
    rw [w.frame _ (by unfold Bitmap.Region; decide)]
    exact ix
  have data : Saved entry h u :=
    saved.keep (fun b hb => (w.frame _ hb.away).trans (keep b (.inl hb)))
  have join : Piece image h (after entry h mark (withMemory entry h P) n k (.retry next)) u 0 := by
    apply retry_piece w.pc w.state paid' ix'
    intro _ _
    have bound := live.fuel.2
    refine ⟨by omega, ?_, ?_, data.message, data.lo, data.hi, ?_, ?_, ?_⟩
    · change ((p,f)::st.1).length + k = 26
      rw [List.length_cons]
      have := live.length
      omega
    · intro i hi
      change Function.update st.2 (Refresh.pos (2^25) n) a i = _
      by_cases same : i = Refresh.pos (2^25) n
      · rw [same,Function.update_self]
        rfl
      · rw [Function.update_of_ne same]
        have ne : i.val ≠ 2^25 - (n+1) := fun e => same (Fin.ext e)
        exact live.tape i (by omega)
    · intro i hi
      refine Eq.trans ?_ (live.target.table i hi)
      unfold MachineState.getWord32
      rw [w.frame _ (by
        unfold Bitmap.Region
        rw [alignToDword_toNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt
          (by omega : 16736256+4*i < 2^64)]
        omega),keep _ (.inl (.inr ?_))]
      rw [alignToDword_toNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt
        (by omega : 16736256+4*i < 2^64)]
      omega
    · intro x
      rw [w.frame _ (by split <;> unfold Bitmap.Region <;> decide),
        keep _ (.inl (.inl (by split <;> decide)))]
      exact live.target.tokens x
    · intro m eq
      refine ⟨⟨u,data,w.tables,eq⟩,?_⟩
      apply stable.keep _ _ live.tables.2
      intro b hb
      have bound := stable.bounds _ hb
      unfold Retained at bound
      rw [eq b (.inr (by omega))]
      exact (w.frame b.val (by unfold Bitmap.Region; omega)).trans
        (keep b.val (.inr (.inr hb)))
  obtain ⟨_,path⟩ := join
  exact ⟨_,.steps r path⟩

end Alias29.U2752.Signer.Scan
