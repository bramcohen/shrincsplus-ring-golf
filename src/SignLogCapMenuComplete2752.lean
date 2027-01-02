import SignLogCapMenuBack2752
import SignLogCapMenuExit2752
import SignLogCapChildTip2752

/-! See docs/reduction/SignLogCapChildMenu2752.md. The frame argument of
OwnerMenu2752 with a counted path and the two live half certificates. -/
namespace Alias29.U2752.Signer.OwnerMenu
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open OwnerTip Scan.Stores WordMem
open SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open LogHeads.Bucket.Site.ChildInsert (CacheOK Frozen Silent Retained tipStored tipValue)
open Menu.Physical (Halves choice)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
set_option maxRecDepth 24000
set_option maxHeartbeats 1800000

variable {s t u v entry : MachineState} {p : Word} {f a n : Nat} {q : Hash}

theorem resultPrefix (e : Entry s p f a n) (b : Back q s u v p f a n)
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

theorem tipSilent (e : Entry s p f a n) (back : Back q s u v p f a n)
    (done : OwnerTip.Done v t p f a n) : Silent v t := by
  apply Silent.outside
  intro z _ hi
  have start := e.list_lo
  have frame := e.frame_lo
  have room := e.room
  have sep := e.apart
  apply done.frame back.toReturned z
  · rintro rfl; rw [small (by omega)] at hi; omega
  · rintro rfl; rw [small (by omega)] at hi; omega
  · intro i found eq
    have range := search_found found
    rw [eq,small (by omega)] at hi
    omega

theorem menuPrefix (e : Entry s p f a n) (frozen : Frozen entry s) (act : (args s f a n).owner.toNat < 2^(entry.getMem 4376).toNat) (cache : CacheOK q entry s) :
    ∃ u t b, b ≤ 7*n+1722 ∧ Prefix SignerLog.image q ownerStop s t b ∧ u.pc = 0x6f60 ∧
      u.getMem 4320 = entry.getMem 4320 ∧ Halves q entry s u (args s f a n) ∧
      Result q s u t p f a n ∧ CacheOK q entry t ∧ Retained s t ∧ Silent u t := by
  obtain ⟨u,v,b,bound,pre,pc,pos,halves,back,ok,keep,postMenu⟩ := frontPrefix e frozen act cache
  obtain ⟨t,post,done⟩ := Installed.finishPrefix q e.site e.site.code_at back.toReturned
  have silent := tipSilent e back done
  have cost : OwnerTip.cost v a n ≤ 7*n+9 := cost_bound
  exact ⟨u,t,b+OwnerTip.cost v a n,by omega,pre.trans post,pc,pos,halves,resultPrefix e back done,
    silent.cache ok,keep.trans silent.keep,postMenu.trans silent⟩

def requested (q : Hash) (entry s : MachineState) (f a n : Nat) :=
  let g := args s f a n
  tipValue q entry g.owner.toNat (choice g s 0) (choice g s 1)

theorem tipPrefix {xs : List RowLabel} (e : Entry s p f a n) (frozen : Frozen entry s)
    (act : (args s f a n).owner.toNat < 2^(entry.getMem 4376).toNat) (cache : CacheOK q entry s) (clear : s.getReg .x26 = 0)
    (ok : xs.Nodup) (live : n < xs.length)
    (older : ∀ j (hj : j < n), LogHeads.Bucket.Record s (w (a+32*j)) (xs[j]'(lt_trans hj live)))
    (current : requested q entry s f a n = xs[n]) :
    ∃ u t b, b ≤ 7*n+1722 ∧ Prefix SignerLog.image q ownerStop s t b ∧
      Result q s u t p f a n ∧ CacheOK q entry t ∧ Retained s t ∧
      (∀ i, i < 2 → t.getMem (Cached.ptr (args s f a n) s i+56) ≠ 0) ∧
      LogHeads.Bucket.Record t (w (a+32*n)) xs[n] ∧ read t (a+32*n+24) = xs[n].val % 256 ∧
      read t (a+32*n+28) = 0 ∧ t.getReg .x26 = 0 ∧ read t (f+4) = a+32*n+32 ∧
      t.getMem 0x2008 = s.getMem 4320 := by
  obtain ⟨u,t,b,bound,path,_,pos,halves,r,ct,keep,silent⟩ := menuPrefix e frozen act cache
  have own : (args s f a n).owner = BitVec.ofNat 64 (args s f a n).owner.toNat :=
    Menu.Physical.asWord _
  refine ⟨u,t,b,bound,path,r,ct,keep,?_,tipStored r clear pos own
    (halves 0 (by decide)).1 (halves 1 (by decide)).1 ok live older current⟩
  intro i hi
  rw [silent.flags _ (halves i hi).2.1]
  exact (halves i hi).2.2

end Alias29.U2752.Signer.OwnerMenu
