import OwnerMenuCall2752

/-! The complete owner tip and menu under one deterministic HASH function. -/

namespace Alias29.U2752.Signer.OwnerMenu
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open OwnerTip Scan.Stores
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 800000

variable {s t u v : MachineState} {p : Word} {f a n : Nat} {q : Hash}

open WordMem

def plan (q : Hash) (s u : MachineState) (f a n : Nat) :=
  let x := reply q s u f a n
  search s.mem (Cached.low x) (Cached.high x) a n

theorem Back.lookup_eq (b : Back q s u v p f a n) (e : Entry s p f a n) :
    lookup v a n = plan q s u f a n := by
  have lo := e.list_lo
  have hi := e.room
  rw [lookup,b.root.x15,b.root.x16]
  exact search_congr (fun z hz ht => b.mem z (e.outside z (by omega)) (.inl ht)) (by omega)

structure Result (q : Hash) (s u t : MachineState) (p : Word) (f a n : Nat) : Prop where
  pc : t.pc = dispatch s p
  ports : Cached.Ports t
  saved : Saved s t
  link : t.getReg .x1 = p+28
  dst : t.getReg .x8 = w (a+32*n+32)
  divisor : t.getReg .x27 = s.getReg .x27
  twins : t.getReg .x26 = flag s (plan q s u f a n).found
  root : Cached.Root (args s f a n) (reply q s u f a n) t
  left : t.getWord32 ((args s f a n).link 0) = (Cached.ptr (args s f a n) s 0).truncate 32
  right : t.getWord32 ((args s f a n).link 1) = (Cached.ptr (args s f a n) s 1).truncate 32
  position : t.getMem 0x2008 = s.getMem 4320
  start : read t f = a
  last : read t (f+4) = a+32*n+32
  label : read t (a+32*n+24) = (Cached.low (reply q s u f a n) &&& 255#64).toNat
  twin : read t (a+32*n+28) = if (plan q s u f a n).found.isSome then 1 else 0
  earlier : ∀ i, (plan q s u f a n).found = some i → read t (i+28) = 1
  frame : ∀ z : Word, Outside s f z → z.toNat ≠ f →
    (z.toNat < a+32*n ∨ a+32*n+32 ≤ z.toNat) →
    (∀ i, (plan q s u f a n).found = some i → z.toNat ≠ i+24) → t.getMem z = s.getMem z

protected theorem result (e : Entry s p f a n) (b : Back q s u v p f a n)
    (d : OwnerTip.Done v t p f a n) : Result q s u t p f a n := by
  have lo := e.frame_lo
  have hi := e.room
  have al := e.align
  have apart := e.apart
  have start := e.list_lo
  have found := b.lookup_eq e
  have base : (args s f a n).dest.toNat = a+32*n := small (by omega)
  have keep (z : Word) (sep : z.toNat ≠ f) (tag : z.toNat ≠ a+32*n+24)
      (old : ∀ i, (plan q s u f a n).found = some i → z.toNat ≠ i+24) :
      t.getMem z = v.getMem z := by
    apply d.frame b.toReturned z
    · rintro rfl; rw [small (by omega)] at sep; contradiction
    · rintro rfl; rw [small (by omega)] at tag; contradiction
    · intro i eq h
      rw [found] at eq
      have range := (search_found eq).2.1
      apply old i eq
      rw [h,small (by omega)]
  have root (z : Word) (hz : a+32*n ≤ z.toNat ∧ z.toNat < a+32*n+24) :
      t.getMem z = v.getMem z := by
    apply keep z (by omega) (by omega)
    intro i eq
    have range := (search_found eq).2.1
    omega
  have link {i : Nat} (h : i < 2) : t.getWord32 ((args s f a n).link i) =
      v.getWord32 ((args s f a n).link i) := by
    rw [getWord32_eq,getWord32_eq,root]
    rw [alignToDword_toNat,e.valid.link_nat h]
    omega
  have cur : read v f = a := by
    refine Eq.trans ?_ e.first
    rw [OwnerTip.read,OwnerTip.read,getWord32_eq,getWord32_eq,b.mem]
    · exact e.outside _ (by rw [alignToDword_toNat,small (by omega)]; omega)
    · rw [alignToDword_toNat,small (by omega)]; omega
  obtain ⟨tag,twin⟩ := d.new b.toReturned
  rw [byte,b.root.x15] at tag
  rw [found] at twin
  have saved : Saved s t := by
    intro r hr
    refine Eq.trans (d.keep r ?_) (b.saved r hr)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  refine ⟨?_,⟨(d.keep _ (by decide)).trans b.ports.state,(d.keep _ (by decide)).trans b.ports.mode,
    (d.keep _ (by decide)).trans b.ports.src,(d.keep _ (by decide)).trans b.ports.len,
    (d.keep _ (by decide)).trans b.ports.dst⟩,saved,(d.keep _ (by decide)).trans b.link,d.dst,
    (d.keep _ (by decide)).trans b.divisor,
    ?_,⟨?_,?_,(d.keep _ (by decide)).trans b.root.x15,(d.keep _ (by decide)).trans b.root.x16⟩,
    (link (i := 0) (by decide)).trans b.left,(link (i := 1) (by decide)).trans b.right,?_,?_,
    d.last b.toReturned,tag,twin,?_,?_⟩
  · rw [d.pc,dispatch,dispatch,b.saved .x7 (by decide)]
  · rw [d.twins,found]
    cases (plan q s u f a n).found with
    | none => exact b.twins
    | some _ => rfl
  · exact (root (args s f a n).dest (by omega)).trans b.root.first
  · refine (root ((args s f a n).dest+8) ?_).trans b.root.second
    rw [e.valid.dest_add _ (by decide),show (8 : Word).toNat = 8 from rfl]
    omega
  · have h : (0x2008 : Word).toNat = 0x2008 := rfl
    refine (keep 0x2008 (by omega) (by omega) ?_).trans b.position
    intro i eq
    have range := (search_found eq).1
    omega
  · refine (d.words (k := f) b.toReturned ⟨by omega,by omega⟩ (by omega) (by omega) (by omega) ?_).trans cur
    intro i eq
    have range := (search_found eq).1
    omega
  · intro i eq
    rw [← found] at eq
    exact (d.matched b.toReturned eq).1
  · intro z out sep away old
    exact (keep z sep (by omega) old).trans (b.mem z out (by omega))

#print axioms OwnerMenu.result

/-- The complete path stops at resume or seek. The two cold/hot decisions
are priced using the flags at entry. The intervening state u is the
actual root HASH setup, after both child links have been installed. -/
theorem run (q : Hash) (e : Entry s p f a n) :
    ∃ u t, MenuMiss.Path q s u (halves s f a n) ∧ u.pc = 0x6f60 ∧
      MenuMiss.Path q u t 1 ∧ Result q s u t p f a n := by
  obtain ⟨u,v,prefix',pc,tail,b⟩ := front q e
  obtain ⟨t,finish',d⟩ := OwnerTip.finish e.site.code_at b.toReturned
  exact ⟨u,t,prefix',pc,tail.trans (.steps finish'),OwnerMenu.result e b d⟩

theorem priced (q : Hash) (e : Entry s p f a n) :
    PaidSign.Piece image q (fun t => ∃ u, Result q s u t p f a n) s
      (Menu.price (args s f a n) s) := by
  obtain ⟨u,t,head,_,tail,out⟩ := run q e
  have combined := head.trans tail
  have paid : PaidSign.Piece image q (fun t => ∃ u, Result q s u t p f a n) s
      (Menu.price (args s f a n) s + 0) := by
    refine PaidSign.Piece.bind combined ?_
    rintro _ rfl
    exact ⟨0,.next ⟨u,out⟩⟩
  exact paid

theorem piece (q : Hash) (e : Entry s p f a n) :
    PaidSign.Piece image q (fun t => ∃ u, Result q s u t p f a n) s 49 := by
  obtain ⟨ordinary,path⟩ := priced q e
  have h := Menu.price_cases (args s f a n) s
  exact ⟨ordinary,path.weaken (by omega) le_rfl⟩

private theorem Result.stable (r : Result q s u t p f a n) (e : Entry s p f a n)
    (z : Word) (hz : z.toNat < 0x1928 ∨ 0x800000 ≤ z.toNat) : t.getMem z = s.getMem z := by
  have lo := e.frame_lo
  have sep := e.apart
  have hi := e.list_hi
  refine r.frame z ?_ (by omega) (by omega) ?_
  · rcases hz with hz|hz
    · exact ⟨.inl hz,.inl (by omega)⟩
    · exact e.outside z (by omega)
  · intro i eq
    obtain ⟨lo,range,_,_⟩ := search_found eq
    omega

theorem Result.keeps (r : Result q s u t p f a n) (e : Entry s p f a n) :
    Keeps s t := by
  intro z hz
  have := hz.bounds
  exact r.stable e z (by omega)

theorem Result.table (r : Result q s u t p f a n) (e : Entry s p f a n) :
    Menu.Table t := e.table.keep (r.keeps e)

theorem Result.degree (r : Result q s u t p f a n) (e : Entry s p f a n) :
    ∀ j < 2, MenuMiss.degree t j ≤ 7 := by
  intro j hj
  rw [MenuMiss.degree,r.stable e _ (by decide)]
  exact e.degree j hj

#print axioms run
#print axioms priced
#print axioms piece
#print axioms Result.keeps

end Alias29.U2752.Signer.OwnerMenu
