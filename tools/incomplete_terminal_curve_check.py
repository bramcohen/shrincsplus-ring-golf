"""Price interpolation through an ordinary word and a product of repairs."""
from incomplete_terminal_round_check import marked,node
for r in range(2,29):
    l,b=(4,6) if r<4 else (6,7) if r<8 else (7,8)
    m,w=r*(b-l),8*(r-1)-r*l
    for a in range(9):
        def f(e):
            def p(i):
                return node(a,e,i) if e else marked(a,r,i)
            return (1+sum(p(i)*(i+1) for i in range(4)))**3 * (p(5)+p(6)**2)
        assert f(0)**m<=f(l)**(m-w)*f(b)**w
print("243 composite chords")
