import Uniform2752ReaderPacketLinks

/-! From chronological first reads to the exact terminal mark.
The key comparison fixes only the quotient of the public key. -/
namespace Uniform2754.Compiler.Tape.ReaderService
open ShrincsGolf
open _root_.Alias29.Images.Pk (merge repeatQ pkRootOf)
open ReadLog PacketLinks
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 10000
variable {sz : Sizes}

def Recorded (es : List (Entry sz)) (q : Query) (w : BitVec 256)
    (tail : List (Entry sz)) : Prop :=
  Missing q tail ∧ ∃ pre, es = pre ++ .read q w :: tail

namespace Route
variable (s : Route sz)

theorem tip_hit {q r : Query} {a b : BitVec 256} {es tail : List (Entry sz)}
    (recorded : Recorded es q a tail) (plain : Plain q)
    (source : s.stage q = .tipStart) (terminal : s.stage r = .tipEnd)
    (next : s.link q a = r) (hit : s.tip es r = some (projection 119 131 b.toFin)) :
    (s.quote es r).bid.target b.toFin := by
  obtain ⟨miss,pre,eq⟩ := recorded
  have prior : s.prior es .tipStart r := ⟨q,a,pre,tail,plain,source,next,eq,miss,trivial⟩
  simp only [quote, terminal, if_pos prior]
  exact hit

theorem key_hit {q r t : Query} {a b c : BitVec 256} {es mid tail : List (Entry sz)}
    (one : Recorded mid q a tail) (two : Recorded es r b mid)
    (pq : Plain q) (pr : Plain r)
    (source : s.stage q = .keyStart) (relay : s.stage r = .keyMiddle)
    (terminal : s.stage t = .keyEnd) (first : s.link q a = r) (second : s.link r b = t)
    (hit : keyMark s.pk c.toFin) : (s.quote es t).bid.target c.toFin := by
  obtain ⟨mq,u,eq⟩ := one
  obtain ⟨mr,v,er⟩ := two
  have chain : s.triple es t := ⟨r,b,v,mid,pr,relay,second,er,mr,
    q,a,u,tail,pq,source,first,eq,mq,trivial⟩
  simp only [quote, terminal, if_pos chain]
  exact hit

theorem public_hit (free start finish : Query → Prop)
    (hs : s.stage = PacketLinks.stage free start finish) (hl : s.link = PacketLinks.link)
    (pk : PublicKey) (same : s.pk = pk.toNat)
    (p : BitVec 128 × BitVec 128) (a b c : BitVec 256)
    (es mid tail : List (Entry sz)) (one : Recorded mid (merge p) a tail)
    (two : Recorded es (repeatQ 0 a) b mid)
    (f : free (merge p)) (g : free (repeatQ 0 a)) (h : free (repeatQ 1 b))
    (hit : pkRootOf p c = pk) : (s.quote es (repeatQ 1 b)).bid.target c.toFin := by
  obtain ⟨src,first⟩ := key_start free start finish p f a
  obtain ⟨relay,second⟩ := key_middle free start finish a b g
  have last := key_end free start finish b h
  rw [← hs] at src relay last
  rw [← hl] at first second
  apply s.key_hit one two (plain_merge p) (plain_repeat a).1 src relay last first second
  rw [same]
  exact root_mark p c pk hit

end Route
end
end Uniform2754.Compiler.Tape.ReaderService
