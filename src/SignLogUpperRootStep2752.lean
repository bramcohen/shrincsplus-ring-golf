import SignLogUpperChain2752

/-! See SignLogUpperBoard2752.md. -/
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

variable {x : Index}

theorem Board.root_miss (b : Board l M H n 0) (root : H.active = 1)
    (front : Front (line l M 1) n ((H.frame 1).step+1) []) :
    Board l M H.advanced n 0 := by
  apply b.advance
  unfold Heap.top
  rw [root]
  exact front

theorem Board.root_step (b : Board l M H n 0) (size : Sizes l M)
    (need : Need M H H.active) (d : Demand (line l M 1) pack n (x::xs))
    (root : H.active = 1) (front : RootFront l M H n)
    (L : Ledger) : Walk l M (rootNext l H L) (x::xs) := by
  obtain ⟨pre,tail,eq,chain,rest⟩ := front
  rw [rootNext,chain]
  cases tail with
  | nil =>
    exact ⟨n,b.root_miss root rest,need.restate _ _,d⟩
  | cons i tail =>
    rw [List.map_cons] at rest
    have mem : i ∈ bucket H := by rw [eq]; simp
    have addr : recAddr l (H.pa 1) i ∈ H.rootChain l := by
      rw [chain_eq]
      exact List.mem_map_of_mem mem
    have room := b.room size (j := H.pa 1) (by unfold Heap.pa; omega) (pa_bound l H)
    let cu := (recAddr l (H.pa 1) i + 28).truncate 32
    have nz : cu ≠ 0 := (tagged_link (pa_bound l H) room addr).2
    have board := b.save_root root nz eq rfl rest.hit.1
    obtain ⟨head,more⟩ := d.emit rest
    refine ⟨root,n+1,i,xs,board,more,?_,?_,?_⟩
    · change i < ((H.cursored cu).frame ((H.cursored cu).pa 1)).recs.length
      rw [saved_pa,Heap.cursored,restate_recs]
      exact bucket_bound mem
    · change ((H.cursored cu).frame 1).cur =
        (recAddr l ((H.cursored cu).pa 1) i + 28).truncate 32
      rw [saved_link root,saved_pa]
    · change x::xs = pack (rootPair (H.cursored cu) i) :: xs
      rw [saved_pair,head]

theorem Walk.at_root {c : Config} (w : Walk l M c xs) (stop : c.phase = .stopped) :
    c.H.active = 1 := by
  unfold Walk at w
  rw [stop] at w
  exact w.1

theorem Walk.emit {c : Config} (w : Walk l M c (x::xs)) (stop : c.phase = .stopped) :
    c.H.veto = false ∧ Walk l M ⟨c.H,.seek,L₀⟩ xs ∧
      ∃ i, i < (c.H.frame (c.H.pa 1)).recs.length ∧
        (c.H.frame 1).cur = (recAddr l (c.H.pa 1) i + 28).truncate 32 ∧
        x = pack (rootPair c.H i) := by
  unfold Walk at w
  rw [stop] at w
  obtain ⟨root,n,i,tail,b,d,lt,link,eq⟩ := w
  obtain ⟨head,rfl⟩ := List.cons.inj eq
  have need : Need M c.H c.H.active := by
    intro j up lo
    have := up.le
    omega
  exact ⟨b.clear,⟨n,b,need,d⟩,i,lt,link,head⟩

#print axioms Board.root_miss
#print axioms Board.root_step
#print axioms Walk.at_root
#print axioms Walk.emit
end Alias29.U2752.LogHeap.Logical.Upper
