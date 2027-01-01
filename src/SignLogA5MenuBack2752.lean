import SignLogA5MenuRoot2752

/-! See SignLogA5MenuSides2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Sides
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height)
open Alias29.U2752.Signer.Scan.Stores.Cached (Args Valid ptr Side WalkRegs)
open Uniform2752.Digest (Place)
open Issue (ownerStop)
open Cache (Slot Paired Hot addrOf halfSlot halfAddr credit)
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 3000000

variable {h : Height} {L : Finset (Slot h)} {s t u v : MachineState} {g : Args} {p : Place}
  {o : Fin h.count} {i : Fin 2} {k : Fin 25}

variable {l r tip : Word} {f a n : ℕ} {q : Hash}

theorem Answer.keep {z : BitVec 256} (out : Answer g s t z) (valid : Valid g)
    (L : Finset (Slot h)) : Cache.Keep L s t := by
  apply Cache.Keep.region
  intro b lo hi
  have := valid.lo
  apply out.frame b (.inr (by omega))
  constructor
  · rintro rfl; omega
  · rintro rfl
    rw [valid.dest_add _ (by decide),show (8 : Word).toNat = 8 from rfl] at hi
    omega

theorem Answer.link {z : BitVec 256} (out : Answer g s t z) (valid : Valid g)
    {j : ℕ} (hj : j < 2) : t.getWord32 (g.link j) = s.getWord32 (g.link j) := by
  unfold MachineState.getWord32
  rw [out.frame _ (valid.link_away hj).1 (valid.link_away hj).2]

theorem exit (e : Alias29.U2752.Signer.OwnerMenu.Entry s tip f a n) (setup : Probe.Setup s t tip f a n)
    (stage : Linked (Alias29.U2752.Signer.OwnerMenu.args s f a n) l r t u) :
    ¬ Direct.inside Issue.OwnerExit.windows (u.getMem 0x1928 &&& ~~~1#64) := by
  obtain ⟨w,c,save⟩ := setup.prior
  have ra : u.getMem 0x1928 = w.getReg .x1 := congrArg Prod.fst (stage.saved.trans save)
  rw [ra,c.link,e.site.even]
  rcases e.site with rfl|rfl|rfl <;> decide

theorem selectors (e : Alias29.U2752.Signer.OwnerMenu.Entry s tip f a n) (setup : Probe.Setup s t tip f a n)
    (stage : Linked (Alias29.U2752.Signer.OwnerMenu.args s f a n) l r t u) :
    ptr (Alias29.U2752.Signer.OwnerMenu.args s f a n) s 0 = l ∧ ptr (Alias29.U2752.Signer.OwnerMenu.args s f a n) s 1 = r :=
  ⟨(setup.spill.selector e.valid (i := 0) (by decide)).2.symm.trans stage.sel.1,
   (setup.spill.selector e.valid (i := 1) (by decide)).2.symm.trans stage.sel.2⟩

theorem back (e : Alias29.U2752.Signer.OwnerMenu.Entry s tip f a n) (setup : Probe.Setup s t tip f a n)
    (stage : Linked (Alias29.U2752.Signer.OwnerMenu.args s f a n) l r t u)
    (out : Answer (Alias29.U2752.Signer.OwnerMenu.args s f a n) u v (q (Alias29.U2752.Signer.Scan.Stores.Cached.query u (Alias29.U2752.Signer.OwnerMenu.args s f a n) l r))) :
    Alias29.U2752.Signer.OwnerMenu.Back q s u v tip f a n := by
  obtain ⟨w,c,save⟩ := setup.prior
  have store := stage.saved.trans save
  have ra : u.getMem 0x1928 = w.getReg .x1 := congrArg Prod.fst store
  have pc := out.pc.trans (congrArg (· &&& ~~~1#64) ra)
  have regs := out.regs.trans store
  simp only [Alias29.U2752.Signer.Scan.Stores.Cached.regs,Prod.mk.injEq] at regs
  obtain ⟨h1,h3,h4,h6,h7,h8,h9,h28,h29,h30,h31⟩ := regs
  have walk := out.walk.trans (stage.walk.trans setup.regs)
  obtain ⟨x,y⟩ := selectors e setup stage
  have keep := stage.copy.inputs 4320 (by decide)
  refine ⟨c.returned e.toReady pc e.site.even h4 h8 h9,out.ports,?_,h1.trans c.link,
    walk.x27,walk.x26,?_,?_,?_,out.position.trans (keep.trans (setup.spill _ (by decide))),?_⟩
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact Eq.trans (by assumption) (c.keep _ (by decide))
  · rw [Alias29.U2752.Signer.OwnerMenu.reply,Alias29.U2752.Signer.Scan.Stores.Menu.rootRequest,x,y]
    exact out.root
  · rw [out.link e.valid (by decide),stage.left,x]
  · rw [out.link e.valid (by decide),stage.right,y]
  · intro z hz other
    have own := e.owner
    have hi := e.list_hi
    have ja : (Alias29.U2752.Signer.OwnerMenu.args s f a n).dest.toNat = a+32*n := Alias29.U2752.Signer.OwnerTip.small (by omega)
    have safe : Alias29.U2752.Signer.MenuMiss.Safe (Alias29.U2752.Signer.OwnerMenu.args s f a n).owner.toNat z := by
      dsimp only [Alias29.U2752.Signer.OwnerMenu.args]
      rw [Alias29.U2752.Signer.OwnerTip.small (by omega)]
      exact hz.2
    refine (out.frame z (safe.imp_right And.left) ⟨?_,?_⟩).trans
      ((stage.frame z safe ?_).trans (setup.spill z hz.1))
    · rintro rfl; omega
    · rintro rfl
      rw [e.valid.dest_add _ (by decide),show (8 : Word).toNat = 8 from rfl] at other
      omega
    · rintro rfl
      rw [e.valid.dest_add _ (by decide),show (16 : Word).toNat = 16 from rfl] at other
      omega

#print axioms Answer.keep
#print axioms Answer.link
#print axioms exit
#print axioms selectors
#print axioms back
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Sides
