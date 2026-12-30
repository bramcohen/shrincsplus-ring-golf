"""Read-only pilot manifests for CostTasks2752. One module per line."""
from collections import defaultdict
import csv
import hashlib
from pathlib import Path
import re
import sys

U = 'Uniform2754'
P = 'Uniform2752FinalPProduct'
C = P+'Cell12_16'
L = U+'Load21'
R = U+'RimArithmetic'
F = R+'Fusion'
B = U+'PairedLow'
H = U+'PairedHigh'


def names(prefix, suffixes):
    return [prefix+s for s in suffixes.split()]


def manifest(card):
    pilot = {
        'P1': names(P,'CellMeta') + names(C,'StepD Data'),
        'P2': names(P,'CellCompare') + names(C,'StepG Data'),
        'P3': [P+'GuardQ12'] + names(C,'Defs StepG Data') + names(P+'Cell12_32','Defs StepG Data'),
        'P4': [P+'CellSlots'] + names(C,'StepB1 StepB1b StepB2a StepB2 Data'),
        'P4compat': [C+'DenseCompat'],
        'P5': names(P,'EdgeWeights CellConvolution') + names(C,'Defs StepB1 StepB1b StepB2a StepB2 Data'),
        'P6': names(P,'CellRound GuardQ12') + names(C,'StepF1 StepF StepG Data'),
        'L1': names(U,'LoadPoly Host') + names(L,'A Stage1 Join Sizes'),
        'L2': [U+'LoadPolyProof', L+'Stage5'],
        'L3': [U+'LoadReuse'] + names(L,'Stage1LL Stage1LR Stage1RL Stage1RR Stage1 Stage2 Stage3'),
        'L4': [U+'LoadRecord', L+'Records4', L+'Stage4'],
        'L5': [U+'LoadResidue', L+'Records4', L+'Stage4'],
        'B3': names(B,'Run28B4X0 Run28B4X4 Run28B4X7 Run28Done'),
    }
    if card in pilot:
        return [], pilot[card]+(names(L,'Join Sizes') if card in ('L2','L3','L4','L5') else [])
    if card in ('F1','F2'):
        depots = names(F,'DepotEarly34 DepotLate34')
        stage = []
        roots = []
        for side,k in [('Early',900),('Late',500)]:
            prefix = F+side+'34Trim'
            stage.extend(prefix+f'Block{k}At{i}N6' for i in range(0,48,6))
            stage.append(prefix+f'Tree{k}At0N48')
            roots.append(prefix+f'Tree{k}At0N184')
        return (depots if card=='F1' else stage), depots+stage+roots+[F+'Completed34',U+'ChainRimAccepted']
    if card=='F3':
        stage = names(R,'DefOneValues DefDoubleValues DefShutTargetValues DefShutSideValues DefCenter EndLagValues EndLastValues')
        return stage,stage+names(R,'DefOne DefDouble DefSide EndCenter EndSecond EndLast')
    if card=='F4':
        stage = [R+'EndExact78']
        return stage,stage+names(R,'DoubleCheck CenterCheck OneCheck MarginCheck')+[U+'ChainRimBridge']
    if card in ('B1','B1seven'):
        tag = '9' if card=='B1' else '7'
        stage = [B+f'Profile{q}B{tag}' for q in (17,28)]
        return stage,stage+[stage[0]+'OK']+names(stage[1],'L W OK')+[B+'Run28B'+tag,B+'Run28Done']
    if card=='B2':
        stage = names(B,'Run17B10 Run28B4')
        return stage,[B+'Generate']+stage+names(B,'Run17Done Run28Done')
    if card in ('B4','B4Q34','B4Q44'):
        q = card[-2:] if card!='B4' else '30'
        tags = [f'Q{q}B{b}' for b in range(10,1,-1)]
        tags += [f'Q{q}B1U{u}' for u in ([16,32] if q=='30' else [16,32,64])]
        stage = [H+t+'Data' for t in tags]
        bundle = {'30':'Q30B4Q30B3Q30B1U16Q30B1U32','34':'Q34B1U16Q34B1U32Q44B8Q44B7',
                  '44':'Q44B2Q44B1U16Q44B1U32Q30B9'}[q]
        consumers = [H+'Bundle'+bundle,H+'Q'+q+'Entry',H+'Bind']
        if q!='30':
            consumers.append(H+'Q'+q+'B1U64Joined')
        return stage,[U+'ChainCompactHighQ'+q]+stage+names(H+tags[0],'Wide K0 K1 K2 K3 K4 K5 Joined')+consumers
    raise ValueError(card)


def merges(path):
    assert hashlib.sha256(path.read_bytes()).hexdigest()=='585c04f2b5b4d91e28d2d160604e2ab4a4d963dece21ab42336d1d77a002fafa'
    groups = defaultdict(list)
    src = Path(__file__).resolve().parents[1]/'src'
    with path.open(encoding='utf-8') as f:
        for row in csv.DictReader(f,delimiter='\t'):
            m = row['module']
            g = re.fullmatch(r'(Uniform2754PairedLowRun(\d+)B\d+)X(\d+)',m)
            if g and not row['best_s']:
                data = (src/(m+'.lean')).read_text()
                if data.startswith('import '+g[1]+'\n') and data.count('import ')==1:
                    groups[g[1],g[2]].append((int(g[3]),m))
    assert len(groups)==198 and sum(map(len,groups.values()))==654
    for parent,q in sorted(groups):
        files = sorted(groups[parent,q])
        for i,(_,m) in enumerate(files):
            print(m, files[i-i%3][1], B+'Run'+q+'Done')


if __name__=='__main__':
    if sys.argv[1]=='merges':
        merges(Path(sys.argv[2]))
    else:
        staged,targets = manifest(sys.argv[1])
        for name in (staged if '--stage' in sys.argv else targets):
            print(name)
