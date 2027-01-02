import SignLogA5TipFinish2752
import OwnerMenu2752

/-! See SignLogA5TipAppend2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Append
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.OwnerTip
open WordMem
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

variable {s t u v : MachineState} {p lo hi : Word} {a b n k f : Nat} {im : Image}

open Alias29.U2752.Signer.Scan.Stores
open Alias29.U2752.Signer.OwnerMenu
open Uniform2752.Digest (Place)
variable {q : Hash}

-- Alias29.U2752.Signer.OwnerMenu.result is private. Recover the same interface from the log-image Done.
theorem installed (e : Entry s p f a n) (b : Back q s u v p f a n)
    (d : Alias29.U2752.Signer.OwnerTip.Done v t p f a n) : Alias29.U2752.Signer.OwnerMenu.Result q s u t p f a n := by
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
    rw [Alias29.U2752.Signer.OwnerTip.read,Alias29.U2752.Signer.OwnerTip.read,getWord32_eq,getWord32_eq,b.mem]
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

theorem placed (site : Alias29.U2752.Signer.OwnerMenu.Site p) : CodeAt image p Alias29.U2752.Signer.OwnerTip.code := by
  rcases site with rfl|rfl|rfl <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

theorem resumeBlocks {d : Place} (e : Entry s p f a n) (back : Back q s u v p f a n)
    (pass : s.getReg .x7 = 0) :
    ∃ t, GoodBlocks q Issue.ownerStop (.leaf d) v t (cost v a n) 0 ∧ Alias29.U2752.Signer.OwnerTip.Done v t p f a n ∧
      Alias29.U2752.Signer.OwnerMenu.Result q s u t p f a n ∧ t.pc = resumePC p := by
  obtain ⟨t,run,done⟩ := finishAt (placed e.site) back.toReturned
  have out := installed e back done
  have pc : t.pc = resumePC p := by rw [out.pc,dispatch,if_pos pass]
  have stop : ¬ Direct.inside Issue.OwnerExit.windows t.pc := by
    rw [pc]
    rcases e.site with rfl|rfl|rfl <;> decide
  exact ⟨t,Sides.quietBlocks q d run stop,done,out,pc⟩

theorem resume {d : Place} (e : Entry s p f a n) (back : Back q s u v p f a n)
    (pass : s.getReg .x7 = 0) :
    ∃ t, good q Issue.ownerStop (.leaf d) v t (cost v a n) ∧ Alias29.U2752.Signer.OwnerTip.Done v t p f a n ∧
      Alias29.U2752.Signer.OwnerMenu.Result q s u t p f a n ∧ t.pc = resumePC p := by
  obtain ⟨t,path,rest⟩ := resumeBlocks (d := d) e back pass
  exact ⟨t,path.good,rest⟩

#print axioms installed
#print axioms placed
#print axioms resume
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Append
