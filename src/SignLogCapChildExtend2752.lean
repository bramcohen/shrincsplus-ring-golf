import SignLogCapChildLive2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "Storage and the tip case". -/
namespace Alias29.U2752.Signer.OwnerMenu
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open OwnerTip Scan.Stores
open LogHeads.Bucket.Site
open LogHeads.Bucket.Site.ChildInsert
open SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 1800000

variable {s t u entry : MachineState} {p : Word} {f a n : Nat} {q : Hash} {P : Word → Prop}

def PriorSlots (P : Word → Prop) (f a n : Nat) :=
  ∀ x, P x → OwnerOffer.Entry x ∧ f < x.toNat ∧
    (x.toNat + 32 ≤ a+32*n ∨ a+32*n+32 ≤ x.toNat)

theorem Result.occupied (r : Result q s u t p f a n) (e : Entry s p f a n)
    (prior : PriorSlots P f a n) (clear : t.getReg .x26 = 0)
    (keep : Retained s t) : OccupiedFrame P s t := by
  have mem (x : Word) (hx : P x) (i : Word) (hi : i.toNat ≤ 16) :
      t.getMem (x+i) = s.getMem (x+i) := by
    obtain ⟨valid,lower,sep⟩ := prior x hx
    unfold OwnerOffer.Entry at valid
    have pos := BitVec.toNat_add_of_lt (show x.toNat + i.toNat < 2^64 by omega)
    apply r.frame
    · exact e.outside _ (by omega)
    · omega
    · omega
    · intro j found
      have h := r.twins
      rw [found,flag,clear] at h
      exact False.elim ((by decide : (0 : Word) ≠ 1) h)
  refine ⟨r.frozen e (entry := s) (fun _ _ => rfl) 4376 (.inl (by decide)),keep,?_,fun x hx => mem x hx 8 (by decide),fun x hx => mem x hx 16 (by decide)⟩
  intro x hx
  simpa only [add_zero] using mem x hx 0 (by decide)

theorem Result.liveTip (r : Result q s u t p f a n) (e : Entry s p f a n)
    (act : (args s f a n).owner.toNat < 2^(t.getMem 4376).toNat)
    (flags : ∀ i, i < 2 → t.getMem (Cached.ptr (args s f a n) s i+56) ≠ 0) :
    LiveTip t (w (a+32*n)) := by
  refine ⟨args s f a n,s,rfl,e.valid,e.table.bounds e.valid e.degree,act,?_,flags⟩
  intro i hi
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · exact r.left
  · exact r.right

theorem tipExtension {xs : List RowLabel} (e : Entry s p f a n) (frozen : Frozen entry s)
    (c : Choices entry) (prior : PriorSlots P f a n)
    (act : (args s f a n).owner.toNat < 2^(entry.getMem 4376).toNat)
    (cache : CacheOK q entry s) (clear : s.getReg .x26 = 0)
    (ok : xs.Nodup) (live : n < xs.length)
    (older : ∀ j (hj : j < n), LogHeads.Bucket.Record s (w (a+32*j)) (xs[j]'(lt_trans hj live)))
    (current : requested q entry s f a n = xs[n]) :
    ∃ u t b, b ≤ 7*n+1722 ∧ Prefix SignerLog.image q ownerStop s t b ∧
      Result q s u t p f a n ∧ CacheOK q entry t ∧ Frozen entry t ∧ OccupiedFrame P s t ∧
      EntryTree t 0 (w (a+32*n)) ∧ LiveTip t (w (a+32*n)) ∧
      (∀ i, i < 2 → t.getMem (Cached.ptr (args s f a n) s i+56) ≠ 0) ∧
      LogHeads.Bucket.Record t (w (a+32*n)) xs[n] ∧ read t (a+32*n+24) = xs[n].val % 256 ∧
      read t (a+32*n+28) = 0 ∧ t.getReg .x26 = 0 ∧ read t (f+4) = a+32*n+32 ∧
      t.getMem 0x2008 = s.getMem 4320 := by
  obtain ⟨u,t,b,cost,run,r,ct,keep,flags,recNew,tag,twin,zero,last,pos⟩ :=
    tipPrefix e frozen act cache clear ok live older current
  exact ⟨u,t,b,cost,run,r,ct,r.frozen e frozen,r.occupied e prior zero keep,
    r.leaf e frozen c act ct flags,r.liveTip e (by rw [r.frozen e frozen 4376 (.inl (by decide))]; exact act) flags,flags,recNew,tag,twin,zero,last,pos⟩

end Alias29.U2752.Signer.OwnerMenu
