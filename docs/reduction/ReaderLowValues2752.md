# Forward column values at all valid degrees

W21.171 specializes NonceLowMarks2752 on 915807da9. In Nonce.Count
write stageNode p u j i e for limbs of u at (p,j,i,e) when e < 36
and the zero triple otherwise. With the variables of NonceDeepTop,
the ordinary link target is

~~~lean
theorem ordinaryStepAt (e : ℕ) (lo : e < (Bottom.cap j).val)
    (away : j.val = 45 → e < 34) :
    Unary.decode (h (Unary.query hd (Unary.tag (w (initial i.val j.val)) e)
      (stageNode p (U S h) j i (e+1)))) 131 = stageNode p (U S h) j i e
~~~

Use the single unfoldU calculation of ordinaryClose with unaryReply
and decode131. At a parent the initial value at rowCap follows from
the single pairReply calculation of parentClose before closing. The
ordinary step applies throughout the parent because the row is below
45 and capRad is 131. At row 45 use seedLabel at 35. At e = 34 use
guardLabel and decode135. For e below 34 use the ordinary link.
This gives Follows with capRad at every row and includes the case
where the guard selects the seed itself.
