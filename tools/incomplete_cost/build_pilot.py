#!/usr/bin/env python3
"""Build the two reference binaries used by fold_pilot.py and group_words.py.

    build_pilot.py RANK_CPP FOLD_CPP OUT_DIR

RANK_CPP is pack_join_round_rank.cpp and FOLD_CPP the suffix fold printed by
`multi_deep_wide.py cpp`; neither is in this repository. OUT_DIR receives `rank` (unchanged
source) and `up`: the fold with upward rounding, stopped after cut 28, and with counters added.
For each cut it prints the diagnostic total, the numbers of multiply-adds whose operands are
nonzero in the reuse step, the return step, the word product and the monomial step, and the
number of terms of the same block when its output is summed directly into the two degrees that
the entry reads (names of the latest word with its centers, older names) with the divisor k!.
The counters do not change any value. Needs clang++.
"""
from pathlib import Path
import subprocess, sys

def patch(s, old, new):
    assert s.count(old) == 1, old
    return s.replace(old, new)

def main(rank_cpp, fold_cpp, out):
    out.mkdir(parents=True, exist_ok=True)
    subprocess.run(['clang++', '-O3', '-std=c++17', '-ffp-model=strict', str(rank_cpp), '-o', str(out / 'rank')], check=True)
    s = Path(fold_cpp).read_text()
    s = patch(s, 'int H;', 'int H;unsigned long long ops[4],col;')
    s = patch(s, 'U[i][j+l][a][u-j][c+d-l]+=z*F[j+l]*C[u][j]*phi[l];',
              '{U[i][j+l][a][u-j][c+d-l]+=z*F[j+l]*C[u][j]*phi[l];ops[0]++;}')
    s = patch(s, 'val+=U[i][l+r][x][y][z]*C[a-i][r]*ldexp(1.,-(b==32?8:9)*r);',
              '{R uu=U[i][l+r][x][y][z];val+=uu*C[a-i][r]*ldexp(1.,-(b==32?8:9)*r);if(uu)ops[1]++;}')
    s = patch(s, 'r+=W[variant][m][k][a-k][i]*X[i][x][y][z];',
              '{R ww=W[variant][m][k][a-k][i],xx=X[i][x][y][z];r+=ww*xx;if(ww&&xx)ops[2]++;}')
    s = patch(s, 'dst[z]+=Y[x][y][z]*v.w;', '{dst[z]+=Y[x][y][z]*v.w;if(Y[x][y][z])ops[3]++;}')
    s = patch(s, '     for(int m=0;m<16;m++){\n      for(int variant=0;variant<2;variant++){auto& A=(variant?M:Z)[m][a];',
              '''     int ns=0;{bool seen[4*N]={};for(int i=0;i<=a;i++)for(int x=0;x<=n-l;x++)for(int y=0;y<=n-l-x;y++)for(int z=0;z<=n-l-x-y;z++)if(X[i][x][y][z])seen[x+y+z]=true;for(bool q:seen)ns+=q;}
     for(int m=0;m<16;m++){
      for(int variant=0;variant<2;variant++){auto& A=(variant?M:Z)[m][a];
      {int nm=0;for(auto z:A)if(z.l==l&&z.j<=n)nm++;int ni=0;for(int i=0;i<=a;i++){bool any=false;for(int k=0;k<=a;k++)if(W[variant][m][k][a-k][i])any=true;ni+=any;}
       if(nm&&ns){col+=(unsigned long long)ni*ns+(unsigned long long)nm*ns;}}''')
    s = patch(s, 'fclose(f);printf("%d %d %.11g\\n",H-1,b,total);fflush(stdout);',
              'fclose(f);printf("%d %d %.11g nonzero ops %llu %llu %llu %llu collapsed %llu\\n",H-1,b,total,ops[0],ops[1],ops[2],ops[3],col);'
              'fflush(stdout);ops[0]=ops[1]=ops[2]=ops[3]=col=0;if(b==28)return 0;')
    s = '#include <cfenv>\n' + patch(s, 'H=atoi', 'assert(!fesetround(FE_UPWARD));H=atoi')
    (out / 'up.cpp').write_text(s)
    subprocess.run(['clang++', '-O3', '-std=c++17', '-ffp-model=strict', str(out / 'up.cpp'), '-o', str(out / 'up')], check=True)

if __name__ == '__main__':
    if len(sys.argv) != 4:
        sys.exit(__doc__)
    main(Path(sys.argv[1]), Path(sys.argv[2]), Path(sys.argv[3]))
