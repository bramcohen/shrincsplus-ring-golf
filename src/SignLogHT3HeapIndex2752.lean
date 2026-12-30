import Top2752ScanIndices
import Top2752ScanDescend
import Top2752ScanMoreIndices
import Top2752ScanFinished

/-! See SignLogHT3HeapReturn2752 and SignLogHT3HeapCost2752. -/
namespace Alias29.U2752.Top.Mem.SignerHeap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8000

def Within (L R es : List Ent) :=
  ∀ e ∈ es, e.li < L.length ∧ e.ri < R.length

def Linked (H : Heap) (j : Nat) :=
  Within (H (2*j)).es (H (2*j+1)).es (H j).es

def Links (H : Heap) := ∀ j, 2 ≤ j → j < 412 → Linked H j

variable {H A H' : Heap} {j : Nat} {m : MachineState}

private theorem project : ∀ (S : Shape) (st : St) (B : Heap),
    Wf S → S.nodes.Nodup → Indexed S st → (∀ i ∈ S.nodes, A i = flatten S st B i) →
    (A S.top).es = st.es ∧ ∀ i ∈ S.nodes, i < 412 → Linked A i
  | .tip j, .tip es, B, w, _, _, eq => by
    have e := eq j List.mem_cons_self
    rw [flatten,setH,if_pos rfl] at e
    refine ⟨by rw [Shape.top,e]; rfl,?_⟩
    intro i hi lt
    rw [Shape.nodes,List.mem_singleton] at hi
    exact absurd (hi ▸ lt : j < 412) (Nat.not_lt_of_ge w.1)
  | .join j sl sr, .join es l r s q, B, w, nd, ix, eq => by
    obtain ⟨_,_,el,er,wl,wr⟩ := w
    obtain ⟨_,il,ir,bounds,_⟩ := ix
    rw [Shape.nodes,List.nodup_cons,List.mem_append,not_or,List.nodup_append] at nd
    obtain ⟨⟨nl,nr⟩,dl,dr,dis⟩ := nd
    rw [Shape.nodes] at eq
    simp only [flatten] at eq
    have e := eq j List.mem_cons_self
    rw [flatten_outside _ _ _ _ nr,flatten_outside _ _ _ _ nl,setH,if_pos rfl] at e
    let B₀ := setH B j ⟨es,s,q,0,[]⟩
    obtain ⟨le,lp⟩ := project sl l B₀ wl dl il (by
      intro i hi
      rw [eq _ (List.mem_cons_of_mem _ (List.mem_append_left _ hi)),
        flatten_outside _ _ _ _ (fun h => dis i hi i h rfl)])
    obtain ⟨re,rp⟩ := project sr r (flatten sl l B₀) wr dr ir
      (fun i hi => eq _ (List.mem_cons_of_mem _ (List.mem_append_right _ hi)))
    rw [el] at le
    rw [er] at re
    refine ⟨by rw [Shape.top,e]; rfl,?_⟩
    intro i hi lt
    rw [Shape.nodes,List.mem_cons,List.mem_append] at hi
    rcases hi with rfl | h | h
    · rw [Linked,e,le,re]
      exact fun a ha => ⟨(bounds a ha).1,(bounds a ha).2.1⟩
    · exact lp i h lt
    · exact rp i h lt
  | .tip _, .join _ _ _ _ _, _, _, _, h, _ => h.elim
  | .join _ _ _, .tip _, _, _, _, h, _ => h.elim

theorem links_start {x : Half} (ix : HalfIndexed 1 rootShapes.1 rootShapes.2 x) :
    Links (retryHeap x) := by
  intro k lo hi
  rcases root_covers k lo (by omega) with l | r
  · exact (project (A := retryHeap x) _ _ (fun _ => emptyNode) root_kids.wl root_nodes.1 ix.1
      (fun i h => flatten_outside _ _ _ _ (root_kids.dlr i h))).2 k l hi
  · exact (project (A := retryHeap x) _ _ (flatten rootShapes.1 x.l fun _ => emptyNode)
      root_kids.wr root_nodes.2 ix.2.1 (fun _ _ => rfl)).2 k r hi

private theorem pairs_ok {L R : List Ent} {U V : List Nat}
    (l : ∀ i ∈ U, i < L.length) (r : ∀ i ∈ V, i < R.length) (n : Nat) :
    ∀ p ∈ (pairsB j L R U V).take n, p.1 < L.length ∧ p.2 < R.length := by
  intro p hp
  obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp (List.mem_of_mem_take hp)
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
  exact ⟨l i hi,r k (List.mem_filter.mp hk).1⟩

private theorem use_ok (j : Nat) (L R F : List Ent) : ∀ ps es out,
    (∀ p : Nat × Nat, p ∈ ps → p.1 < L.length ∧ p.2 < R.length) →
    Within L R es → PathInv (fun r => Within L R r.1) (useB j L R F ps es out)
  | [], _, _, _, ok => ok
  | p :: ps, es, out, pairs, ok => by
    have tail := fun x hx => pairs x (List.mem_cons_of_mem p hx)
    unfold useB
    split
    · exact use_ok j L R F ps es _ tail ok
    · refine PathInv.bind (askB_indices j L R p) fun e eq => use_ok j L R F ps _ _ tail ?_
      intro x hx
      rcases List.mem_append.mp hx with old|last
      · exact ok _ old
      rw [List.mem_singleton] at last
      subst x
      exact (show ∀ q : Nat × Nat, q = p → q.1 < L.length ∧ q.2 < R.length from
        fun _ h => h.symm ▸ pairs p List.mem_cons_self) (e.li,e.ri) eq

private theorem take_le (n : Nat) (es : List Ent) : (es.take n).length ≤ es.length := by
  rw [List.length_take]; exact min_le_right _ _

private theorem grow (c : Completed H j H') (i : Nat) : (H i).es.length ≤ (H' i).es.length := by
  by_cases e : i = j
  · subst i
    exact c.old.length_le.trans (take_le _ _)
  rw [c.other i e]

theorem links_advance (old : Links H) (c : Completed H j H')
    (here : j < 412 → Within (H (2*j)).es (H (2*j+1)).es (H' j).es) : Links H' := by
  intro i lo hi e he
  have ok : e.li < (H (2*i)).es.length ∧ e.ri < (H (2*i+1)).es.length := by
    by_cases eq : i = j
    · subst i; exact here hi e he
    rw [c.other _ eq] at he
    exact old i lo hi e he
  exact ⟨ok.1.trans_le (grow c _),ok.2.trans_le (grow c _)⟩

theorem batch_indices (T : Leaves) (lo : 2 ≤ j) (hi : j < 412)
    (old : Links H) (d : Descending m A H j) (fin : FinishedFrames m H j) :
    PathInv (fun G => Within (H (2*j)).es (H (2*j+1)).es (G j).es)
      (batchNode T j H) := by
  obtain ⟨_,cur,_⟩ := d.join lo hi
  have kl := (fin (2*j) (by omega) (by omega)).kid
  have kr := (fin (2*j+1) (by omega) (by omega)).kid
  unfold batchNode
  rw [if_neg (Nat.not_le_of_gt hi)]
  refine PathInv.bind (moreB_indices _ _ _ _ _ _ _ _ _ _ cur.indices) fun F more => ?_
  have ok : Within (H (2*j)).es (H (2*j+1)).es F := by
    obtain ⟨added,rfl,bounds⟩ := more
    intro e he
    rcases List.mem_append.mp he with prev|fresh
    · exact old j lo hi e prev
    have hx := bounds e fresh
    exact ⟨lt_of_lt_of_le hx.1 (take_le _ _),
      lt_of_lt_of_le hx.2.1 (take_le _ _)⟩
  refine PathInv.bind (use_ok _ _ _ _ _ _ _ (pairs_ok kl.idx kr.idx _) ok) fun r hr => ?_
  change Within _ _ ((setH H j ⟨r.1,(H j).s,(H j).q,F.length,loneB r.1 r.2⟩) j).es
  rw [setH,if_pos rfl]
  exact hr

#print axioms links_start
#print axioms links_advance
#print axioms batch_indices
end Alias29.U2752.Top.Mem.SignerHeap
