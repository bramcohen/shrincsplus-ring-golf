import PhysicalMenuEndpoints2752

/-! PhysicalMenu2752.md, Reviewed payload and links. -/
namespace Alias29.U2752.Signer.MenuChain.Replay
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Wire
set_option autoImplicit false

structure Slots (I : Type) where
  index : I → ℕ
  address : I → Word
  nonce : I → Fin 5
  child : I → Bool → I

variable {I : Type} (A : Slots I) (L : Finset I) (x : I)

def Links (a : Word) : Prop :=
  (A.index x < 20 → (extractWord32 a 0).toNat = (A.nonce x).val) ∧
  (20 ≤ A.index x → ∀ j : Bool, A.child x j ∈ L ∧ A.index (A.child x j) < 20 ∧
    (extractWord32 a (if j then 1 else 0)).zeroExtend 64 = A.address (A.child x j))

theorem Links.grow {a : Word} {M : Finset I} (h : Links A L x a) (sub : L ⊆ M) :
    Links A M x a :=
  ⟨h.1,fun half j => ⟨sub (h.2 half j).1,(h.2 half j).2⟩⟩

theorem links_meta {a b : Word} (ha : Links A L x a) (hb : Links A L x b) :
    (A.index x < 20 → extractWord32 b 0 = extractWord32 a 0 ∧
      (extractWord32 a 0).toNat < 5) ∧
    (20 ≤ A.index x → ∀ j : Bool, ∃ y ∈ L, A.index y < 20 ∧
      (extractWord32 a (if j then 1 else 0)).zeroExtend 64 = A.address y ∧
      (extractWord32 b (if j then 1 else 0)).zeroExtend 64 = A.address y) := by
  constructor
  · intro quarter
    exact ⟨BitVec.eq_of_toNat_eq ((hb.1 quarter).trans (ha.1 quarter).symm),
      by rw [ha.1 quarter]; exact (A.nonce x).isLt⟩
  · intro half j
    exact ⟨A.child x j,(ha.2 half j).1,(ha.2 half j).2.1,
      (ha.2 half j).2.2,(hb.2 half j).2.2⟩

def Bounded (z : Triple) := (z.hi ++ (z.mid ++ z.lo)).toNat < 2^121*131

structure Payload (s t : MachineState) (S T : ℕ → Triple) (ds dt : ℕ) : Prop
    extends Endpoints s t (A.address x) (A.index x) S T where
  leftMark : load s (A.address x+24) = S ds
  rightMark : load t (A.address x+24) = T dt
  small : Bounded (load s (A.address x+24))
  otherSmall : Bounded (load t (A.address x+24))
  leftLink : Links A L x (s.getMem (A.address x+48))
  rightLink : Links A L x (t.getMem (A.address x+48))

theorem fill {s t u v : MachineState} {q r : Hash} {hdr : Word}
    {base nonce ds dt : ℕ} {S T : ℕ → Triple}
    (hs : Follows q s hdr base nonce S) (ht : Follows r t hdr base nonce T)
    (sd : ds ≤ 7) (td : dt ≤ 7) (fixed : 20 ≤ A.index x → S 0 = T 0)
    (ls : Links A L x (s.getMem (A.address x+48)))
    (lt : Links A L x (t.getMem (A.address x+48)))
    (bs : Bounded (spec q s hdr base ds nonce).2)
    (bt : Bounded (spec r t hdr base dt nonce).2)
    (left : Done s u hdr (A.address x) (spec q s hdr base ds nonce))
    (right : Done t v hdr (A.address x) (spec r t hdr base dt nonce)) :
    Payload A L x u v S T ds dt ∧ u.getMem (A.address x+56) = 131 ∧
      v.getMem (A.address x+56) = 131 := by
  obtain ⟨sr,sm⟩ := installed hs sd left
  obtain ⟨tr,tm⟩ := installed ht td right
  refine ⟨⟨⟨sr,tr,fixed⟩,sm,tm,?_,?_,?_,?_⟩,left.flag,right.flag⟩
  · rw [left.mark]; exact bs
  · rw [right.mark]; exact bt
  · rw [left.links]; exact ls
  · rw [right.links]; exact lt

#print axioms Links.grow
#print axioms links_meta
#print axioms fill
end Alias29.U2752.Signer.MenuChain.Replay
