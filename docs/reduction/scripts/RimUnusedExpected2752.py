"""Price two unused expected lists in the direct Trim route."""
import base64
import re
import subprocess


def git(*args):
    return subprocess.check_output(["git",*args])


def main():
    assert __debug__
    for ref in ("315d20a4c","c62a59a2c"):
        files = ["src/Uniform2754RimArithmeticFusion"+stage+"34DataClosed2752.lean"
                 for stage in ("Early","Late")]
        hits = git("grep","-l","-w","expected",ref,"--",
                   "src/*RimArithmetic*.lean","src/ShrinkTrim*.lean","src/ShrinkGrid*.lean")
        assert hits.decode().splitlines()==[ref+":"+f for f in files]
        for file in files:
            src = git("show",ref+":"+file)
            assert src.count(b"expected")==1
            p = src.index(b"def expected")
            q = src.index(b"\nend ",p)+1
            body = src[p:q]
            assert not re.search(rb"^(def |theorem |#)",body[1:],re.M)
            nums = re.findall(rb"0x[0-9a-f]+",body)
            packed = bytearray()
            for x in nums:
                n = int(x,16)
                width = (n.bit_length()+7)//8
                packed.extend(width.to_bytes(2,"big"))
                packed.extend(n.to_bytes(width,"big"))
            print(ref,file[34:41],len(src),len(body),len(nums),sum(map(len,nums)),
                  len(base64.b85encode(packed)))


if __name__=="__main__":
    main()
