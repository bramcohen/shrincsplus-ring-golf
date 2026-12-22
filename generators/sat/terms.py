"""Emit one rate family using the late_product alphabet enumeration."""
from argparse import ArgumentParser
from itertools import chain, product

from rates import pieces

FAMILIES = ((0,16), (1,16), (1,32), (1,64), (2,16), (3,16))


def main():
    args = ArgumentParser(description=__doc__)
    args.add_argument("family", type=int, choices=range(len(FAMILIES)))
    b,u = FAMILIES[args.parse_args().family]
    for i,o,t in product(range(2 if b else 1),range(2),range(3)):
        terms = pieces(u,b,i,o,t)
        print(28,b,i,o,t,len(terms))
        for (center,lo,hi,de,dl,extra),coef in terms:
            print(coef,*center,*lo,*hi,de,dl,len(extra),*chain.from_iterable(extra))


if __name__ == "__main__":
    main()
