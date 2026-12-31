"""Cost attribution on the frozen signer projection, without reading Lean sources."""
from pathlib import Path
import json
import sys
from hashlib import sha256


def main(folder):
    assert __debug__
    graph = (folder/"ix.json").read_bytes()
    omitted = (folder/"skip.txt").read_bytes()
    assert sha256(graph).hexdigest()=="98b8f6709efc7ca8b307d389d4bdab6bfbb9917792a574b1cec2344e8a10b984"
    assert sha256(omitted).hexdigest()=="bf92a6154f692ac2b734ef1837b478ba2ad20928ccd06ea884ac9198e0c07c13"
    x = json.loads(graph)
    skip = set(omitted.decode().split())
    assert len(skip)==58
    roots = ("SignLogOwnerComplete2752","SignLogBootComplete2752",
             "SignCallFloor2752","SignLogCapLocalWitness2752")

    def walk(seed,block=None):
        seen = set()
        todo = list(seed)
        while todo:
            k = todo.pop()
            if k not in x or k in seen or k==block:
                continue
            seen.add(k)
            todo.extend(x[k][1])
        return seen

    def price(nodes):
        return len(nodes),sum(x[k][0] for k in nodes)

    base = walk(roots)
    key = "SignLogS11Complete2752"
    cut = walk([key])-walk([roots[1]])
    assert price(base)==(2077,11583518) and price(cut)==(594,3151861)
    cut -= skip
    for k in [key,"SignLogS11Installed2752","SignLogRetainedIssue2752",
              "Top2752LostBound","Top2752ScanDown","SignLogA5Tail2752"]:
        print(k,*price(cut & walk([k])),*price(cut-walk(roots,k)))
    print("survive",*price(cut & walk(roots,key)))


if __name__=="__main__":
    main(Path(sys.argv[1]))
