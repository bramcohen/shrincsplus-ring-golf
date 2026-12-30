import ReaderIssueMenu2752

/-! Preserve the pending half link as well as live slots, including
when the second probe hits. See ReaderIssueLiveCache2752.md. -/
namespace Alias29.U2752.Signer.ReaderMenu
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.WordMem
open MenuChain (load)
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1200000

def QStep (F : Ref) (h k : Key) (j : Fin 2) (s t : MachineState) : Prop :=
  ∃ a : MachineState, (∀ p, p ≠ h → read a p = read s p) ∧
    (read a h).flag = (read s h).flag ∧
    (read a h).link = replaceWord32 (read s h).link j.val ((ptr k).truncate 32) ∧
    (((read a k).flag ≠ 0 ∧ ∀ p, read t p = read a p) ∨
      ∃ u, Launch F k a u ∧ load u (u.getReg .x6) = (inputs F k).1 ∧
        load u (u.getReg .x7) = (inputs F k).2 ∧
        MenuChain.Done u t F.hdr (ptr k)
          (MenuChain.spec F.q u F.hdr (base k) (degree F k) (tag k)))

theorem QStep.keep {F : Ref} {h k : Key} {s t : MachineState} {j : Fin 2}
    (step : QStep F h k j s t) (v : ValidCache F s) (cold : (read s h).flag = 0)
    (ne : h ≠ k) (leaf : ∀ a, deps F a k) :
    Ensured F k s t ∧ (read t h).flag = 0 ∧
    (read t h).link = replaceWord32 (read s h).link j.val ((ptr k).truncate 32) ∧
    ∀ p, p ≠ h → p ≠ k → read t p = read s p := by
  obtain ⟨a,away,flag,link,probe⟩ := step
  have q : Quiet s a := by
    constructor
    · intro p
      by_cases e : p = h
      · subst p
        exact flag
      · rw [away p e]
    · intro p live
      apply away
      intro e
      subst p
      rw [cold] at live
      contradiction
  have va := quiet v q
  have result : Ensured F k a t ∧ ∀ p, p ≠ k → read t p = read a p := by
    rcases probe with ⟨hitFlag,same⟩ | ⟨u,l,x,y,d⟩
    · have idle : Quiet a t :=
        ⟨fun p => congrArg View.flag (same p),fun p _ => same p⟩
      exact ⟨(warm va hitFlag).move idle,fun p _ => same p⟩
    · have e : MenuChain.spec F.q u F.hdr (base k) (degree F k) (tag k) =
          expected F k := by
        unfold MenuChain.spec
        rw [x,y]
        rfl
      rw [e] at d
      obtain ⟨ok,ext,slot⟩ := preserve va l (leaf a) d
      exact ⟨⟨ok,ext,slot⟩,fun p diff => (other d diff).trans (l.frame p diff)⟩
  refine ⟨result.1.prepend q,?_,?_,fun p ph pk => (result.2 p pk).trans (away p ph)⟩
  · rw [result.2 h ne,flag,cold]
  · rw [result.2 h ne,link]

theorem coldHalf {F : Ref} {o i b} {s t v a : MachineState}
    (valid : ValidCache F s) (cold : (read s (.half o i b)).flag = 0)
    (first : QStep F (.half o i b) (child F o i b 0) 0 s t)
    (second : QStep F (.half o i b) (child F o i b 1) 1 t v)
    (same : ∀ k, read a k = read v k)
    (ready : MenuChain.Ready a F.hdr (base (.half o i b))
      (degree F (.half o i b)) 0 (ptr (.half o i b)))
    (left : a.getReg .x6 = ptr (child F o i b 0))
    (right : a.getReg .x7 = ptr (child F o i b 1)) :
    ∃ z, MenuChain.Path F.q a 243 8 259 z ∧
      Ensured F (.half o i b) s z ∧
      ∀ k, k ≠ .half o i b → k ≠ child F o i b 0 →
        k ≠ child F o i b 1 → read z k = read s k := by
  obtain ⟨x,c0,l0,f0⟩ := first.keep valid cold (by simp [child]) (fun _ => trivial)
  obtain ⟨y,c1,l1,f1⟩ := second.keep x.valid c0 (by simp [child]) (fun _ => trivial)
  obtain ⟨keep,h0,h1⟩ := after_two x y
  have l : Launch F (.half o i b) v a := by
    refine ⟨c1,fun k _ => same k,?_,ready⟩
    change links F (read a (.half o i b)).link (.half o i b)
    rw [same,l1,l0]
    intro j
    have e : j = 0 ∨ j = 1 := by omega
    rcases e with rfl | rfl
    · exact (extractWord32_replaceWord32_other _ _).2.trans
        (extractWord32_replaceWord32_same _ _).1
    · exact (extractWord32_replaceWord32_same _ _).2
  have d : deps F v (.half o i b) := by
    intro j
    have e : j = 0 ∨ j = 1 := by omega
    rcases e with rfl | rfl
    · exact h0.1
    · exact h1.1
  have x0 : load a (a.getReg .x6) = endpoint F o i b 0 := by
    rw [left]
    change (read a (child F o i b 0)).root = _
    rw [same]
    exact h0.2.1
  have x1 : load a (a.getReg .x7) = endpoint F o i b 1 := by
    rw [right]
    change (read a (child F o i b 1)).root = _
    rw [same]
    exact h1.2.1
  obtain ⟨z,path,done,ok,ext,slot⟩ := fill y.valid l d x0 x1
  refine ⟨z,path,⟨ok,keep.trans ext,slot⟩,?_⟩
  intro k kh k0 k1
  exact (other done kh).trans ((same k).trans ((f1 k kh k1).trans (f0 k kh k0)))

#print axioms QStep.keep
#print axioms coldHalf
end Alias29.U2752.Signer.ReaderMenu
