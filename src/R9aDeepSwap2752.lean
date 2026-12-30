import R9aDeepColumns2752

/-! See R9aDeep2752.md. -/
noncomputable section
namespace Alias29.U2752.Signer.Scan.RingRows.Twin.Cross
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.SignerLog.Scan.TargetStages.RowWindow (Charge)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

variable {s t u v : MachineState} {b d j i n : ℕ}

open LogCharge (allowance one_row setup_exact Tags)

theorem alignRows (eq : Fixed s t) (ready : ReadyPair d j s t)
    (a : Tags j s u) (b : Tags j t v) (l : u.mem = s.mem) (r : v.mem = t.mem) :
    AlignedAt d j u v := by
  refine ⟨eq.move (fun x _ => congrFun l x) (fun x _ => congrFun r x),?_,?_⟩
  · by_cases top : j = 45
    · exact iff_of_false (b.seed top) (a.seed top)
    · rw [a.guard,b.guard,if_neg top,if_neg top]
  · intro zero
    obtain ⟨rad,data⟩ := ready (fun last => a.seed last zero)
    exact ⟨b.radix.trans (rad.trans a.radix.symm),
      data.move (kept l r) (buffer_ok _) (width_max _ _)⟩

structure Swapped (h : Hash) (d j : ℕ) (s t u v : MachineState) : Prop where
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
  common : Fixed u v
  keep : HighKeep s t u v
  ready : ReadyPair d j u v
  bounded : 2 ≤ j+1 → RowInput d (j+1) s → RowResult s u (j+1)
  bounded' : 2 ≤ j+1 → RowInput d (j+1) t → RowResult t v (j+1)

theorem oneRow (h : Hash) (l : Start d (j+1) s) (r : Start d (j+1) t)
    (x : s.pc = pc 63) (y : t.pc = pc 63) (eq : Fixed s t)
    (ready : ReadyPair d (j+1) s t) (hj : j < 45) :
    ∃ u v, Swapped h d j s t u v := by
  obtain ⟨p,k,a,ka,px,pl,pm,pt⟩ := setup_exact x l hj
  obtain ⟨q,o,c,oc,qy,qr,qm,qt⟩ := setup_exact y r hj
  rw [eq.cap (j+1) hj] at qr
  have first := alignRows eq ready pt qt pm qm
  obtain ⟨u,v,body⟩ := fillColumns h pl qr px qy first hj le_rfl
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
    pe,pf,re,rf,fl,fr,eq.move fl fr,((highKeep (kept pm qm)).trans body.keep).trans (highKeep last),?_,?_,?_⟩
  · intro _
    exact ⟨(swap_radix pv fv).trans ((body.radix (width_pos _ _)).trans (swap_radix pu eu).symm),
      body.data.move last (buffer_ok _) (width_max _ _)⟩
  · intro lo input
    exact rowBounds input lo hj pt pm me (swap_radix pu eu)
      (body.bounded (input.setup pt))
  · intro lo input
    apply rowBounds input lo hj qt qm mf (swap_radix pv fv)
    rw [eq.cap (j+1) hj]
    exact body.bounded' (input.setup qt)

#print axioms alignRows
#print axioms oneRow
end Alias29.U2752.Signer.Scan.RingRows.Twin.Cross
end
