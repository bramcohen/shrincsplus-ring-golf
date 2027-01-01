import SignLogMenuStart2752
import SignLogOwnerDispatchTree2752
import SignLogOwnerExit2752

/-! The ordinary tree installer completes the ring-to-seek bound.
See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.Signer.Scan
open Stores
open Stores.Owner (Height OutsideMenu OutsideTree)
open Stores.Owner.LogRows (Dispatched Beyond dispatch)
open Stores.Menu (AtSeek Parameters)
open RowWindow (Charge)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

variable {s t u v : MachineState} {d : Height}

structure SearchStart (d : Height) (s t : MachineState) : Prop where
  ready : AtSeek d s t
  storage : ∀ x, RingRows.InputStorage x → t.getMem x = s.getMem x
  tree : ∃ v, SelectedMenu d s v ∧ Dispatched d v t

theorem search_start (a : Parameters s) (menu : SelectedMenu d s v)
    (out : Dispatched d v t) : SearchStart d s t := by
  refine ⟨?_,?_,v,menu,out⟩
  · obtain ⟨u,r,start⟩ := menu
    obtain ⟨w,tree,stack,link,pos,_,mem⟩ := out.tree
    have keep (x : Word) (ne : x ≠ 0x18f8) (small : x.toNat < 0x100000 ∨ 0xff6000 ≤ x.toNat)
        (packet : x ≠ 0x2008) : t.getMem x = v.getMem x :=
      (tree.frame x ⟨packet,by omega,by omega⟩ (by unfold Beyond; omega)).trans (mem x ne)
    have low (x : Word) (hx : x.toNat ≤ 0x1920) (ne : x ≠ 0x18f8) :
        t.getMem x = u.getMem x := by
      refine (keep x ne (by omega) ?_).trans (start.frame _ (.inl (by omega)))
      rintro rfl; exact absurd hx (by decide)
    have retry (x : Word) (hx : RetryWord x) : t.getMem x = s.getMem x := by
      refine (keep x ?_ ?_ ?_).trans ((start.frame _ ?_).trans (r.retry x hx))
      · rintro rfl; exact absurd hx (by unfold RetryWord; decide)
      · rcases hx with small|high
        · simp only [List.mem_cons,List.not_mem_nil,or_false] at small
          rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        · exact .inr high
      · rintro rfl; exact absurd hx (by unfold RetryWord; decide)
      · rcases hx with small|high
        · simp only [List.mem_cons,List.not_mem_nil,or_false] at small
          rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold OutsideMenu <;> decide
        · exact .inr (by omega)
    have fields (x : Word) (lx : 4192 ≤ x.toNat) (ux : x.toNat < 5184) :
        t.getMem x = s.getMem x := by
      refine (low _ (by omega) ?_).trans (r.fields x lx ux)
      rintro rfl; exact absurd ux (by decide)
    refine ⟨tree.seek,tree.stack.trans stack,tree.link.trans link,?_,?_,?_,retry,?_,?_,fields,?_⟩
    · exact tree.position.trans (pos.trans ((start.frame _ (by unfold OutsideMenu; decide)).trans
        (r.fields _ (by decide) (by decide))))
    · exact a.keep (.of_retry retry) (fields _ (by decide) (by decide))
    · intro o ho j hj
      have lim : d.count ≤ 64 := by cases d <;> decide
      have bound : (Menu.flag (128*o+j)).toNat = 0x80000 + 64*(128*o+j) + 56 := by
        rw [Menu.flag,Menu.ptr,Stores.atByte,BitVec.toNat_add,BitVec.toNat_ofNat,
          show (56 : Word).toNat = 56 from rfl,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
      refine (keep _ ?_ (by omega) ?_).trans (start.flags _ (by omega))
      · intro e; rw [e] at bound; change 0x18f8 = _ at bound; omega
      · intro e; rw [e] at bound; change 0x2008 = _ at bound; omega
    · intro x hx
      unfold Bitmap.Region at hx
      refine (keep x ?_ (by omega) ?_).trans ((start.frame _ (.inl (by omega))).trans (r.history x hx))
      all_goals rintro rfl; exact absurd hx (by decide)
    · intro x lx ux ne
      exact (low x ux ne).trans (r.saved x lx ux)
    · intro i hi
      have bound := RingMeta.slot_nat hi
      refine (low _ (by omega) ?_).trans (r.records i hi)
      intro he
      rw [he,show (0x18f8 : Word).toNat = 0x18f8 from rfl] at bound
      omega
  · obtain ⟨u,r,start⟩ := menu
    obtain ⟨w,tree,_,_,_,_,mem⟩ := out.tree
    intro x hx
    refine (tree.frame x ⟨?_,?_,?_⟩ ?_).trans ((mem _ ?_).trans ((start.frame _ ?_).trans (r.storage x hx)))
    all_goals unfold RingRows.InputStorage RingRows.PathStorage RingRows.Storage at hx
    all_goals first | (rintro rfl; exact absurd hx (by decide)) | (unfold OutsideMenu; omega) |
      (unfold Beyond; omega) | omega

theorem to_search (h : Hash) (a : Parameters s) (menu : SelectedMenu d s v) :
    ∃ t, Charge h v t 0 3519 ∧ SearchStart d s t := by
  obtain ⟨u,r,start⟩ := menu
  obtain ⟨t,run,out⟩ := dispatch start.pc start.stack start.depth
  have endpc : t.pc = d.seek := by
    obtain ⟨_,tree,_⟩ := out.tree
    exact tree.seek.pc
  have pre := Issue.OwnerExit.stopped h run (by rw [endpc]; cases d <;> decide)
  have cost : Charge h v t 0 (d.total+390) :=
    ⟨fun post ok => .steps (o := 0) run (.next ok),_,pre,by omega⟩
  exact ⟨t,cost.weaken (by cases d <;> decide),search_start a ⟨u,r,start⟩ out⟩

#print axioms search_start
#print axioms to_search
end Alias29.U2752.SignerLog.Scan.TargetStages
