# Keeping entry trees through a scan

A physical label uses two 64-bit words. Reconstruct its natural value
before applying the owner bound. The 128-bit wire type alone does not
imply that bound, so the record constructor takes it explicitly.

During a scan the entire entry interval is fixed. At each level retain
both payload words and the packed children at offset 16. At a leaf, carry
both menu levels and all opening choices using the same fixed inputs.
The two trees on a positive scan thus remain suitable at the next
root boundary. This comparison applies to scan and callback activity.
An append can write the final word of an older record and needs a
separate argument.
