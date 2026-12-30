import SignLogUpperDispatch2752

/-! See SignLogUpperCatalog2752.md. -/
namespace Alias29.U2752.LogHeap.Logical.Upper
open Uniform2752.GiveUp.LogRows.Orders
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (w count cut choose)
open Traverse
open Alias29.Shortage (Ans)
open scoped Classical
variable {l : Layer} {M : ℕ → List Label} {H G : Heap} {a j n u : ℕ}
  {t : ℕ} {cu : BitVec 32} {xs : List Index} {I : Inputs} {h : Hash} {s : MachineState}

structure Catalog (l : Layer) (I : Inputs) (h : Hash) (M : ℕ → List Label)
    : Prop extends Sizes l M where
  distinct : ∀ j, 2 ≤ j → j < count l → (M j).Nodup
  buckets : ∀ j, j = 2 ∨ j = 3 → ∀ k,
    Bounded (LogHeap.modulus l (j/2)) ((M j).take k)
  tip : ∀ H s, TipAt l I H s →
    (M H.active)[H.top.recs.length]? = some (tipDec l (tipAnswerH l I h H))
  join : ∀ H s i j, MatchAt l I H s i j →
    (line l M H.active).allPairs[H.top.recs.length]? = some (operands H i j) →
    (M H.active)[H.top.recs.length]? = some (OwnerModel.labelDec (h (pairQuery l I H i j)))

variable {y : Label} {L : Ledger}

theorem Catalog.next (cat : Catalog l I h M) (two : 2 ≤ H.active) (lt : H.active < count l)
    (read : (M H.active)[H.top.recs.length]? = some y) :
    y ∉ (M H.active).take H.top.recs.length ∧
    (M H.active).take (H.top.recs.length+1) = (M H.active).take H.top.recs.length ++ [y] ∧
    H.top.recs.length + 1 ≤ (M H.active).length := by
  obtain ⟨bound,rfl⟩ := List.getElem?_eq_some_iff.mp read
  exact ⟨nodup_getElem_not_mem_take (cat.distinct _ two lt) bound,
    take_add_one_eq_snoc _ bound,bound⟩

theorem insert_grow (two : 2 ≤ H.active) (F : Frame)
    (st : F.step = H.top.step) (cur : F.cur = H.top.cur)
    (len : F.recs.length = H.top.recs.length + 1)
    (same : G.frame = Function.update H.frame H.active F)
    (act : G.active = H.active) (veto : G.veto = H.veto) :
    Grow H G ∧ (G.frame H.active).recs = F.recs := by
  have eq : G.frame H.active = F := by rw [same,Function.update_self]
  exact ⟨⟨two,act,veto,by rw [eq,st],by rw [eq,cur],by rw [eq,len],
    fun j ne => by rw [same,Function.update_of_ne ne]⟩,by rw [eq]⟩

theorem Board.insert (b : Board l M H n u) (need : Need M H H.active)
    (d : Demand (line l M 1) pack n xs) (sh : Shape l H none)
    (pend : u = H.active ∨ (u = 0 ∧ count l / 2 ≤ H.active))
    {rs : List Rec} (grow : Grow H G ∧ (G.frame H.active).recs = rs)
    (eq : (M H.active).take (H.top.recs.length+1) = (M H.active).take H.top.recs.length ++ [y])
    (lt : H.top.recs.length + 1 ≤ (M H.active).length)
    (shown : Shows (LogHeap.modulus l (H.active/2)) rs
      ((M H.active).take H.top.recs.length ++ [y])) :
    Running l M G (G.active/2) xs := by
  obtain ⟨g,same⟩ := grow
  have zero := (sh.path _ (UpPath.self H.active) g.two).2.1
  refine ⟨n,b.grow g pend zero ?_,g.need need,d⟩
  unfold DataAt
  rw [g.len,eq,same]
  exact ⟨lt,shown⟩

theorem Walk.tip (cat : Catalog l I h M) (live : Live l I ⟨H,.tip,L⟩ s)
    (w : Walk l M ⟨H,.tip,L⟩ xs) : Walk l M (succ l I h ⟨H,.tip,L⟩) xs := by
  obtain ⟨here,pc,hc⟩ := live.1.1
  have a := TipAt.of_case here pc hc
  have lo := a.tip
  have hi := here.active.2
  have two : 2 ≤ H.active := by have := count_four l; omega
  obtain ⟨n,b,need,d⟩ := w
  obtain ⟨fresh,eq,lt⟩ := cat.next two hi (cat.tip H s a)
  let v := tipAnswerH l I h H
  have old : Shows (LogHeap.modulus l (H.active/2)) H.top.recs
      ((M H.active).take H.top.recs.length) := (b.data _ two hi).2
  obtain ⟨clear,shown⟩ := old.tip lo hi fresh
  have grow := insert_grow (G := H.tipped l v none) two (tipFrame l H v none)
    rfl rfl (by simp [tipFrame]) rfl rfl (by simp [Heap.tipped])
  rw [succ,clear]
  exact b.insert need d live.1.2.2 (.inr ⟨rfl,lo⟩) grow eq lt shown

#print axioms Catalog.next
#print axioms insert_grow
#print axioms Board.insert
#print axioms Walk.tip
end Alias29.U2752.LogHeap.Logical.Upper
