import SignMenuRouteSeek
import OwnerMenu2752

/-! Storage across an arbitrary owner menu tip, including the case
where an earlier label is marked as a twin. -/
namespace Alias29.U2752.Signer.OwnerMenu
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Digest (Place)
open Scan Scan.Stores OwnerTip
open Scan.Attached.Route (Frame)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 900000

variable {s u t old decoded : MachineState} {pc : Word} {f a n : Nat} {q : Hash}
  {A : Word → Prop} {P : Projection} {p : Place} {m b : Nat}

private theorem Result.away (r : Result q s u t pc f a n) (e : Entry s pc f a n)
    (x : Word) (range : x.toNat < 0x100000 ∨ 0x800000 ≤ x.toNat)
    (outside : OwnerMenu.Outside s f x) : t.getMem x = s.getMem x := by
  have lo := e.frame_lo
  have sep := e.apart
  have hi := e.list_hi
  have start := e.list_lo
  refine r.frame x outside (by omega) (by omega) ?_
  intro i eq
  obtain ⟨first,bound,_,_⟩ := search_found eq
  omega

theorem Result.fixed (r : Result q s u t pc f a n) (e : Entry s pc f a n)
    (x : Word) (hx : x.toNat < 0x1928 ∨ (0x1980 ≤ x.toNat ∧ x.toNat < 0x2000) ∨
      (0x2060 ≤ x.toNat ∧ x.toNat < 0x80000) ∨ 0x800000 ≤ x.toNat) :
    t.getMem x = s.getMem x := by
  apply r.away e x (by omega)
  have := e.owner
  unfold OwnerMenu.Outside MenuMiss.Safe MenuMiss.menu
  omega

theorem Result.storage (r : Result q s u t pc f a n) (e : Entry s pc f a n)
    (x : Word) (hx : Retained x) : t.getMem x = s.getMem x := by
  unfold Retained at hx
  exact r.fixed e x (by omega)

theorem Result.other (r : Result q s u t pc f a n) (e : Entry s pc f a n)
    {o : Nat} (ho : o < 64) (ne : o ≠ read s (f+40)) (x : Word)
    (lo : MenuMiss.menu o ≤ x.toNat) (hi : x.toNat < MenuMiss.menu o + 8192) :
    t.getMem x = s.getMem x := by
  unfold MenuMiss.menu at lo hi
  apply r.away e x (by omega)
  unfold OwnerMenu.Outside MenuMiss.Safe MenuMiss.menu
  omega

theorem Result.clear (r : Result q s u t pc f a n) (e : Entry s pc f a n)
    {o : Nat} (ho : o < 64) (ne : o ≠ read s (f+40)) (clear : Menu.Clear o s) :
    Menu.Clear o t := by
  intro j hj
  have loc : (Menu.flag (128*o+j)).toNat = 0x80000 + 64*(128*o+j) + 56 := by
    rw [Menu.flag,Menu.ptr,atByte,BitVec.toNat_add,BitVec.toNat_ofNat,
      show (56 : Word).toNat = 56 from rfl,Nat.mod_eq_of_lt
      (show 0x80000 + 64*(128*o+j) < 2^64 by omega),Nat.mod_eq_of_lt (by omega)]
  exact (r.other e ho ne _ (by unfold MenuMiss.menu; omega)
    (by unfold MenuMiss.menu; omega)).trans (clear j hj)

/-- The table read and both flags for another owner are unchanged.
Consequently an interleaved call to this tip cannot change that price. -/
theorem Result.other_price (r : Result q s u t pc f a n) (e : Entry s pc f a n)
    {g : Cached.Args} (v : Cached.Valid g) (ne : g.owner.toNat ≠ read s (f+40)) :
    Menu.price g t = Menu.price g s := by
  have side (i : Nat) (hi : i < 2) : Menu.halfPrice g t i = Menu.halfPrice g s i := by
    have same : t.getByte (g.table i) = s.getByte (g.table i) := by
      rw [MachineState.getByte,r.storage e _ (.inr ?_)]
      · rfl
      rw [alignToDword_toNat,v.table_nat hi]
      omega
    have ptr : Cached.ptr g t i = Cached.ptr g s i := by rw [Cached.ptr,Cached.ptr,same]
    have lim := (e.table.bounds v e.degree).half_index i hi
    have addr := (v.half hi s).add 56 (by decide)
    rw [show (56 : Word).toNat = 56 from rfl,Cached.ptr,v.half_nat hi] at addr
    have flag := r.other e v.owner ne (Cached.ptr g s i + 56)
      (by unfold Cached.ptr MenuMiss.menu; omega) (by unfold Cached.ptr MenuMiss.menu; omega)
    rw [Menu.halfPrice,Menu.halfPrice,ptr,flag]
  rw [Menu.price,Menu.price,side 0 (by decide),side 1 (by decide)]

theorem Result.retained (r : Result q s u t pc f a n) (e : Entry s pc f a n)
    (support : ∀ x, A x → Retained x) : Frame A s t := by
  intro x hx
  rcases hx with (retry|high)|history|extra|counter|fields
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at retry
    rcases retry with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact r.fixed e _ (.inl (by decide))
  · exact r.storage e _ (.inr high)
  · unfold Bitmap.Region at history
    exact r.fixed e _ (by omega)
  · exact r.storage e _ (support x extra)
  · simp only [Attached.Route.Counter,List.mem_cons,List.not_mem_nil,or_false] at counter
    rcases counter with rfl|rfl|rfl|rfl|rfl <;> exact r.fixed e _ (.inl (by decide))
  · rcases fields with data|data|rfl
    · exact r.fixed e _ (.inl (by omega))
    · exact r.fixed e _ (.inl (by omega))
    · exact r.fixed e _ (.inl (by decide))

theorem Result.move (r : Result q s u t pc f a n) (e : Entry s pc f a n)
    (support : ∀ x, A x → Retained x)
    (before : Attached.Route.Saved A old decoded p m b s) :
    Attached.Route.Saved A old decoded p m b t :=
  before.move (r.retained e support) r.ports.state

theorem Result.memory (r : Result q s u t pc f a n) (e : Entry s pc f a n)
    (stable : Stable P A) (before : P (Bitmap.mem s)) : P (Bitmap.mem t) :=
  stable.keep _ _ before (fun x hx => r.storage e x.val (stable.bounds _ hx))

theorem Result.cursor (r : Result q s u t pc f a n) (e : Entry s pc f a n) :
    t.getMem 0x1908 = s.getMem 0x1908 :=
  r.fixed e _ (.inl (by decide))

theorem priced_saved (q : Hash) (e : Entry s pc f a n)
    (stable : Stable P A) (data : P (Bitmap.mem s))
    (before : Attached.Route.Saved A old decoded p m b s) :
    PaidSign.Piece image q (fun t => ∃ u, Result q s u t pc f a n ∧
      Attached.Route.Saved A old decoded p m b t ∧ P (Bitmap.mem t) ∧
      t.getMem 0x1908 = s.getMem 0x1908) s (Menu.price (args s f a n) s) := by
  refine PaidSign.Piece.bind (c := 0) (priced q e) ?_
  rintro _ ⟨_,r⟩
  exact ⟨0,.next ⟨_,r,r.move e stable.bounds before,r.memory e stable data,r.cursor e⟩⟩

end Alias29.U2752.Signer.OwnerMenu
