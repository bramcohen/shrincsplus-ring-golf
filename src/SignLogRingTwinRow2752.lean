import SignLogRingTwinSetup2752

/-! Transfer equal active data between alternating buffers and
retain the selected records. See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.Signer.Scan.RingRows.Twin
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.SignerLog.Scan.TargetStages.RowWindow (Charge)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

variable {s t u v : MachineState} {b d j i n : ℕ}

open LogCharge (allowance one_row setup_exact siblingTag guardTag)

def Selected (d j : ℕ) (s : MachineState) (a : Word) :=
  ∃ i, i < width d j ∧ ∃ k, k ≤ degree s j ∧
    ((w (initial i j+256*k) = siblingTag s j ∧ Lane (slot j) a) ∨
    (j = 45 ∧ w (initial i j+256*k) = guardTag s j ∧ Lane 8192 a))

structure Finished (h : Hash) (d j : ℕ) (s t u v : MachineState) : Prop where
  left : Charge h s u (width d (j+1)*(1+degree s (j+1)))
    (allowance 1 (width d (j+1)*(1+degree s (j+1))))
  right : Charge h t v (width d (j+1)*(1+degree s (j+1)))
    (allowance 1 (width d (j+1)*(1+degree s (j+1))))
  pc : u.pc = if 2 ≤ j then RingRows.pc 63 else RingRows.pc 218
  other : v.pc = if 2 ≤ j then RingRows.pc 63 else RingRows.pc 218
  l : Start d j u
  r : Start d j v
  frame : Frame s u
  frame' : Frame t v
  common : Common u v
  keep : Retain s t u v
  ready : ReadyPair d j u v
  hit : ∀ a, Selected d (j+1) s a → Agree u v a

theorem row (h : Hash) (l : Start d (j+1) s) (r : Start d (j+1) t)
    (x : s.pc = pc 63) (y : t.pc = pc 63) (eq : Common s t)
    (ready : ReadyPair d (j+1) s t) (hj : j < 45) :
    ∃ u v, Finished h d j s t u v := by
  obtain ⟨p,k,a,ka,px,pl,pm,pt⟩ := setup_exact x l hj
  obtain ⟨q,o,c,oc,qy,qr,qm,qt⟩ := setup_exact y r hj
  rw [eq.degree_eq (j := j+1) hj] at qr
  have first := align eq hj ready pt qt pm qm
  obtain ⟨u,v,body⟩ := columns h pl qr px qy first hj le_rfl
  have pu := body.pc.trans (if_neg (lt_irrefl _))
  have pv := body.other.trans (if_neg (lt_irrefl _))
  obtain ⟨e,eu,pe,re,me⟩ := finish pu hj body.l
  obtain ⟨f,fv,pf,rf,mf⟩ := finish pv hj body.r
  have left := ((Charge.steps h a (by rw [x];decide) (by rw [x];decide) (by omega)).trans
    body.left).trans (Charge.steps h eu (by rw [pu];decide) (by rw [pu];decide) (by decide))
  have right := ((Charge.steps h c (by rw [y];decide) (by rw [y];decide) (by omega)).trans
    body.right).trans (Charge.steps h fv (by rw [pv];decide) (by rw [pv];decide) (by decide))
  rw [Nat.zero_add,Nat.add_zero] at left right
  have fl : Frame s e := (Frame.trans (fun a _ => congrFun pm a) body.frame).trans
    (fun a _ => congrFun me a)
  have fr : Frame t f := (Frame.trans (fun a _ => congrFun qm a) body.frame').trans
    (fun a _ => congrFun mf a)
  have last : Retain u v e f := kept me mf
  refine ⟨e,f,left.weaken (one_row (width_max _ _) ka),right.weaken (one_row (width_max _ _) oc),
    pe,pf,re,rf,fl,fr,eq.move fl fr,((kept pm qm).trans body.keep).trans last,?_,?_⟩
  · intro _
    exact ⟨(swap_radix pv fv).trans ((body.radix (width_pos _ _)).trans (swap_radix pu eu).symm),
      body.data.move last (buffer_ok _) (width_max _ _)⟩
  · rintro z ⟨i,hi,m,hm,hit⟩
    have matchAt : Hit p (initial i (j+1)) m z := by
      rw [Hit,pt.want,pt.guard,pl.path]
      rcases hit with h|⟨e',tag,lane⟩
      · exact .inl h
      · exact .inr ⟨tag.trans (if_pos e').symm,lane⟩
    exact last z (matchAt.large (path_room pl hj)) (body.hit i hi m hm z matchAt)

#print axioms row
end Alias29.U2752.Signer.Scan.RingRows.Twin
