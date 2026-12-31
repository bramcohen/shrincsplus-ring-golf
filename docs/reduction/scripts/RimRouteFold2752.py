"""Measure a sorted-job reconstruction of nine adaptive supports."""
import re
import subprocess


def main():
    assert __debug__
    size = groups = pairs = mult = 0
    for cut in (500,501,502,503,511,512,513,523,900):
        name = f"Uniform2754RimArithmeticScaleAdaptiveCompact{cut}"
        text = subprocess.check_output(["git","show",f"315d20a4c:src/{name}.lean"]).decode()
        claims = text.split("private def allClaims : List Certified := [")[1].split("]")[0]
        keys = list(map(int, re.findall(r"entry(\d+)", claims)))
        assert keys == sorted(set(keys))
        rows = {int(k):re.findall(r"\(d(\d+),e(\d+)\)",xs)
                for k,xs in re.findall(r"private def left(\d+) : List Pair := \[(.*)\]",text)}
        assert set(keys)==set(rows) and all(rows.values())
        d = {k:v.count("(") for k,v in re.findall(r"private def d(\d+) : Hist ℕ := \[(.*)\]",text)}
        e = {k:v.count("(((") for k,v in re.findall(r"private def e(\d+) : Endpoints := \[(.*)\]",text)}
        assert all(d.values()) and all(e.values())
        m = sum(d[a]*e[b] for xs in rows.values() for a,b in xs)
        p = sum(map(len,rows.values()))
        body = text[text.index("private def d0"):text.index("def routes :=")]
        n = len(body.encode())
        print(cut,n,len(keys),p,m)
        size += n
        groups += len(keys)
        pairs += p
        mult += m
    print(size,groups,pairs,mult)


if __name__ == "__main__":
    main()
