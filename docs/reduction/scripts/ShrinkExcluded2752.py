"""Enumerate the two security route closures by source origin, with no Lean calls."""
import argparse
import csv
import hashlib
import io
import re
import subprocess
from pathlib import Path
from collections import Counter
from graphlib import TopologicalSorter

BASE='cae8a714ff12afbe5e04d2c7ca754b8be88a2c0f'
ROOTS=('SecurityClose2752','SecurityBands2752')
EXTERNAL=set('VCVio RiscvZkvm Mathlib Lean Init Std Batteries Aesop Qq Plausible ProofWidgets ImportGraph LeanSearchClient ShrincsGolf ShrincsGolfCandidate'.split())
LAYERS=('recovered-src','unversioned-src','handover-src','excluded-src')

def git(*args):
    return subprocess.check_output(['git',*args]).decode()

def inventory(base):
    tracked={}
    for entry in git('ls-tree','-z',BASE,'src/').split('\0'):
        if entry.endswith('.lean'):
            meta,path=entry.split('\t',1)
            tracked[path[4:-5]]=meta.split()[-1]
    private={}
    for layer in LAYERS:
        for f in (base/layer).glob('*.lean'):
            private.setdefault(f.stem,(layer,f))
    listed={r['module']:int(r['bytes']) for r in csv.DictReader(
            io.StringIO(git('show',BASE+':tables/EXCLUDED.csv')))}
    queue=list(ROOTS)
    rows={}
    with subprocess.Popen(['git','cat-file','--batch'],stdin=subprocess.PIPE,stdout=subprocess.PIPE) as cat:
        while queue:
            m=queue.pop()
            if m in rows:continue
            if m in tracked:
                kind='src'
                cat.stdin.write((tracked[m]+'\n').encode())
                cat.stdin.flush()
                meta=cat.stdout.readline().split()
                data=cat.stdout.read(int(meta[2]))
                assert cat.stdout.read(1)==b'\n'
            elif m in private:
                kind,f=private[m]
                data=f.read_bytes()
            else:
                raise ValueError('missing source for '+m)
            if kind!='src' and len(data)!=listed.get(m):
                raise ValueError('missing or wrong byte count in EXCLUDED.csv: '+m)
            deps=[x for x in re.findall('^import (\\S+)',data.decode(),re.M) if x.split('.')[0] not in EXTERNAL]
            rows[m]=dict(module=m,origin=kind,bytes=len(data),sha256=hashlib.sha256(data).hexdigest(),imports=deps)
            queue.extend(deps)
        cat.stdin.close()
    order=list(TopologicalSorter({m:r['imports'] for m,r in rows.items()}).static_order())
    bits=dict.fromkeys(rows,0)
    for i,m in enumerate(ROOTS):bits[m]=1<<i
    for m in reversed(order):
        for u in rows[m]['imports']:bits[u]|=bits[m]
    for m,r in rows.items():
        r['roots']=['','Close','Bands','both'][bits[m]]
        r['imports']=' '.join(r['imports'])
    if not all(r['roots']=='both' for r in rows.values() if r['origin']!='src'):
        raise ValueError('unexpected root-specific private module')
    return rows


F2='d4b7c89d3f4d7b9bc30b1717d12f8d30650e8385'
OLD='Uniform2754RimArithmeticFusionCompleted34'
NEW='ShrinkTrimComplete2752'
CAP=32*1024**2
TRIM=r'RimArithmeticFusion(Early|Late)34Trim(Block|Tree)\d+At\d+N\d+'

def projection(rows):
    """Redirect one producer, using pinned new files only for names absent from BASE."""
    seen=set()
    todo=list(ROOTS)
    added={}
    with subprocess.Popen(['git','cat-file','--batch'],stdin=subprocess.PIPE,stdout=subprocess.PIPE) as cat:
        while todo:
            m=todo.pop()
            if m==OLD:
                m=NEW
            if m in seen:
                continue
            seen.add(m)
            if m in rows:
                todo.extend(rows[m]['imports'].split())
            else:
                if not re.fullmatch(r'ShrinkTrim\w+|ShrinkDepot2752|Uniform2754\w+Closed2752',m):
                    raise ValueError('unexpected new dependency: '+m)
                cat.stdin.write((F2+':src/'+m+'.lean\n').encode())
                cat.stdin.flush()
                meta=cat.stdout.readline().split()
                data=cat.stdout.read(int(meta[2]))
                assert cat.stdout.read(1)==b'\n'
                added[m]=len(data)
                todo.extend(x for x in re.findall(r'^import (\S+)',data.decode(),re.M)
                            if x.split('.')[0] not in EXTERNAL)
        cat.stdin.close()
    return seen,added


def classify(m,removed):
    x=m.removeprefix('Uniform2754')
    if removed:
        if re.fullmatch(TRIM,x):
            return 'replaced by F2','F2','Direct job and append certificates'
        if x in ('RimArithmeticFusionDepotEarly34','RimArithmeticFusionDepotLate34',
                 'RimArithmeticFusionLate34Data'):
            return 'replaced by F2','F1 support','Closed shelf dependency replaces archived producer'
        raise ValueError('unexpected dropped source: '+m)
    if re.fullmatch(TRIM,x):
        raise ValueError('retained Trim: '+m)
    same=[
        (r'RimArithmetic(Def(DoubleBank|ReducedAtoms|ShutTargetBank|ShutSideBank|OneBank|AB|Compress)|EndLag)',
         'Exact banks','Sixteen named constants with explicit producing expressions'),
        (r'RimArithmeticScale(Bank[0-9]+|EarlyBank|StreamBank|(Adaptive|Reduced)Jobs[0-9]+)',
         'Exact jobs','Use the existing rows or jobs equality in reverse'),
        (r'RimArithmetic(Scale(Two|One|Three|Center|Sides)|EndReduced(Data[0-9]+|Four))',
         'Exact rows partial','Use the proved producer for the named intermediate, retain remaining checks'),
        (r'RimArithmetic(Def(OneValues|DoubleValues|ShutTargetValues|ShutSideValues|Center)|End(LagValues|LastValues))',
         'F3','Define each pair by the right side of its adjacent equality'),
        (r'PairedLowProfile(17|28)B[79]','B1 partial','Use capital and slab on low and wide branches. Keep the high comparison'),
        (r'PairedLowMatrix','M','Use the verified low formula for the 96 explicit keys and the existing default'),
        (r'RimArithmeticFusionEarly(28|34)Data','F partial','Use grid_shelf on the checked row domain. Keep expected and move grid first'),
    ]
    other=[
        (r'PairedLowRun\d+B\d+','B2','Regenerate offers from the selection mask and raw rates, then check digits'),
        (r'PairedHighQ\d+.*Data','B4','Generate dependent sheets in stage order and recheck output and tails'),
        (r'PairedHighQ\d+Entry','B4 consumer','Keep sheet assembly and verification'),
        (r'ChainCompactStore\d+','C','Prototype and tag encoding with a checked decoder'),
        (r'ChainCompactRows\d+','Compact rows','Matrix blob requires a decoder or a new producer'),
        (r'RimArithmeticEndExact78','F4','Inequality witness. Factor exact powers and retain crossTest'),
        (r'RimArithmeticScaleAdaptiveSupport\d+','Support','Preserve endpoint order and coverage. F2 reads these inputs'),
        (r'RimArithmeticEndIntervalGrid\d+','Grid','Grid is a numerical target. Moving it does not remove its bytes'),
        (r'RimArithmeticEndIntervalOutput','Output','Preserve the scaled comparison against the candidate ledger'),
        (r'RimArithmeticReducedStripe.*','Stripes','Packed records require Good or stripe verification'),
        (r'RimArithmeticEndReduced(Pages|Data).*','Reduced','Keep the page certificates and reduced data together'),
        (r'RimArithmetic.*Bank.*','Banks','Packed inputs require their own reconstruction'),
        (r'ChainRimHist.*','Histograms','Preserve slice checks, catalogue and bucket evidence'),
        (r'OutsideTriple.*','Outside','Separate outside-table certificate'),
        (r'Alias29.*','Alias29','Separate Alias29 input or witness'),
        (r'Small.*','Small','Separate plane or small-table witness'),
        (r'PairedLow.*','Low','Separate low-rate bounds or initial data'),
        (r'PairedHigh.*','High','Separate high-rate bounds and terminal data'),
        (r'ChainCompact.*','Compact','Requires compact index or window reconstruction'),
        (r'Chain.*','Chain','Separate chain inputs and inequalities'),
        (r'RimArithmetic.*','Rim','Separate arithmetic input or certificate'),
        (r'HighSource.*','High source','Archive, price or coverage data'),
        (r'U[456]|FullPrice','Price','Separate numerical input or price bound'),
    ]
    for status,rules in [('same method',same),('different method',other)]:
        for pattern,family,reason in rules:
            if re.fullmatch(pattern,x):
                return status,family,reason
    return 'different method','Other','No verified exact replacement identified. Keep pending separate analysis'


def tracked_kind(m, text):
    """Classify source structure. Authorship cannot be inferred from syntax."""
    rules = [
        (r'Uniform2752FinalPProductCellCommon','mixed','review','Generated state banks and shared definitions'),
        (r'Uniform2752ColumnsTargets','literal table','review','Fixed rational targets and selection tests'),
        (r'Alias29HeaderTickets','literal table','candidate','Keep tilts and regenerate rates from the computed row equalities'),
        (r'Alias29PinWeightData|Alias29Alphabet','literal table','no','Packed checked witnesses, no exact expression inferred'),
        (r'Uniform2754RimArithmeticReducedBank4','literal table','review','Recover rank records and preserve Good checks'),
        (r'Alias29Shortage','mixed','review','Offer bounds and shape proofs with large numerical parameters'),
        (r'Uniform2752FinalPProductFullLowDefs','literal table','candidate','Key trees for lowBank, compare the six shape certificates'),
        (r'Alias29CachedRows','literal table','candidate','Cache entries carry fromGrid or fromMark witnesses'),
        (r'Uniform2752FinalPProductEBankDefs','literal table','candidate','Packed shared rank groups, retain edge-bank slice verification'),
        (r'Uniform2752FinalPProductScalarCells[A-E]','literal table','review','Backward scalar tables plus seed and block certificates, retain rounding checks'),
        (r'Uniform2752FinalPProductCell\d+_\d+Defs','literal table','review','Radius and cell banks with checked bounds, preserve cell-specific inputs'),
        (r'Uniform2752FinalPProductCell\d+_\d+(Step.*|Data)','proof batch','no','Generated bank equality and kernel checks, not the underlying literal bank'),
        (r'Uniform2754SmallPanelLoad\d+','proof batch','no','Repeated page and stripe checks'),
        (r'Uniform2754ChainCompactFullPrepared\d+','proof batch','review','Check prepared definitions against the source matrix'),
        (r'Alias29(Sections|Images|Blocks)|Sign(Image|LogCode)2752','literal table','no','Fixed code or image bytes require an independent specification'),
        (r'MorePairs|PairBatch\d+','literal table','review','Separate input rows from computed totals before substitution'),
        (r'Uniform2752FinalPGuardHistReplay','literal table','candidate','Histogram packs have direct block equalities'),
        (r'Alias29Eval\d+','literal table','candidate','Code evaluation equalities, compare CachedRows consumers'),
        (r'Uniform2754RimArithmetic(EndSide|DefTwo)','literal table','candidate','Cached arithmetic with associated proofs'),
        (r'Uniform2754RimArithmeticReduced(Stripe)?Book','index','no','Index of certified declarations'),
        (r'Uniform2754OutsideTripleEdgeTable|WarmPolicyData2752','literal table','no','Policy or edge data, no exact recomputation inferred'),
        (r'Alias29ContactsOrient|Alias29MarkRowsProof|Alias29FastRowsProof|Uniform2752ColumnsTBoundsCells',
         'proof batch','no','Repeated cell or row proofs'),
    ]
    for pattern,kind,fit,reason in rules:
        if re.fullmatch(pattern,m):
            return kind,fit,reason
    if re.search(r'0x[\da-fA-F]{64}|\d{40}',text):
        return 'mixed','review','Large numeral present, no exact producer established'
    if 'Generated by' in text[:2048]:
        return 'proof batch','review','Generator identified in source header'
    return 'proof or definitions','no','No substantial literal table identified'


def tracked_table(rows, out):
    top = sorted((r for r in rows.values() if r['origin']=='src'),
                 key=lambda r:(-r['bytes'],r['module']))[:250]
    with (out/'tracked.tsv').open('x') as f, subprocess.Popen(
            ['git','cat-file','--batch'],stdin=subprocess.PIPE,stdout=subprocess.PIPE) as cat:
        w=csv.writer(f,delimiter='\t',lineterminator='\n')
        w.writerow(['rank','module','bytes','roots','kind','F2','generated_header',
                    'numeric_chars','longest_literal','reason'])
        for i,r in enumerate(top,1):
            m=r['module']
            cat.stdin.write((BASE+':src/'+m+'.lean\n').encode())
            cat.stdin.flush()
            meta=cat.stdout.readline().split()
            data=cat.stdout.read(int(meta[2]))
            assert cat.stdout.read(1)==b'\n' and len(data)==r['bytes']
            text=data.decode()
            kind,fit,reason=tracked_kind(m,text)
            literals=re.findall(r'(?<![\w])(?:0x[0-9a-fA-F]+|\d+)',text)
            w.writerow([i,m,r['bytes'],r['roots'],kind,fit,int('Generated by' in text[:2048]),
                        sum(map(len,literals)),max(map(len,literals),default=0),reason])
        cat.stdin.close()


SCALE='7c68225ebe88913eb88fa0e7249563b40dca1496'

WIDTH='c62a59a2c601966b1edf6add5b43aab7539e0e99'

def width_projection(rows,seen,total,width,out):
    """Redirect all external imports and export replayN in its original namespace."""
    prefix='Uniform2754PairedLowRun'
    old={m for m in seen if m.startswith(prefix)}
    assert len(old)==920
    replacement={}
    manifest=[]
    namespace_delta=0
    def add(m,text):
        deps=re.findall(r'^import (\S+)',text,re.M)
        deps=[d.removesuffix('Closed2752') if d.startswith('Uniform2754PairedLowProfile')
              else d for d in deps]
        assert m not in rows and m not in replacement
        replacement[m]=dict(origin='src',bytes=len(text.encode()),imports=' '.join(deps))
    for f in width.glob('*.lean'):
        data=f.read_bytes()
        manifest.append(f'{hashlib.sha256(data).hexdigest()} {f.stem}\n')
        text=data.decode().replace('.PairedLow.WidthReplay\n','.PairedLow\n')
        namespace_delta+=len(text.encode())-len(data)
        add(f.stem,text)
    digest=hashlib.sha256(''.join(sorted(manifest)).encode()).hexdigest()
    assert digest=='449500a52ccddd5f60100049ba70fdb640c768549893cd0ca895c437acf79556'
    for label in ('Cut','Tests','Digit','Columns'):
        m='ShrinkMask'+label+'2752'
        add(m,git('show',WIDTH+':src/'+m+'.lean'))
    overlay=rows.copy()
    overlay.update(replacement)
    edges=callers=delta=0
    for m in seen.intersection(rows)-old:
        deps=rows[m]['imports'].split()
        targets=old.intersection(deps)
        if not targets:
            continue
        text=git('show',BASE+':src/'+m+'.lean')
        assert hashlib.sha256(text.encode()).hexdigest()==rows[m]['sha256']
        callers+=1
        for t in targets:
            assert t.endswith('Done')
            new=t.replace('LowRun','LowWidthRun')+'Closed2752'
            assert new in replacement and text.count('import '+t+'\n')==1
            edges+=1
            deps[deps.index(t)]=new
            delta+=len(new)-len(t)
            text=text.replace('import '+t+'\n','import '+new+'\n')
        overlay[m]=dict(rows[m],bytes=len(text.encode()),imports=' '.join(deps))
    assert (callers,edges)==(6,38)
    order=set(TopologicalSorter({m:r['imports'].split() for m,r in overlay.items()}).static_order())
    assert order==set(overlay)
    after,extra=projection(overlay)
    assert seen-after==old and after-seen==set(replacement)
    size=sum(r['bytes'] for m,r in overlay.items() if m in after)+sum(extra.values())
    private=sum(r['bytes'] for m,r in overlay.items() if m in after and r['origin']!='src')
    print('width callers',callers,'edges',edges,'imports',delta,'namespace',namespace_delta)
    print('width saving',total-size,'left',size,'private',private,'gap',size-CAP)
    extended_projection(overlay,after,extra,size,out)


RECENT='b2cc1eb156d09f16aee4c14a79fb58bcc877bebe'


def extended_projection(rows,after,extra,total,out):
    """Charge redirects in both old and replacement modules, excluding all audit roots."""
    pairs={OLD:NEW}
    def swap(prefix,a,b,suffixes=('',)):
        for s in suffixes:
            pairs[prefix+a+s]=prefix+b+s
    u='Uniform2754'
    rim=u+'RimArithmetic'
    low=u+'PairedLow'
    swap(u,'PairedHighDuoSchedule','PairedHighDuoSchedulePacked2752')
    swap(u,'ChainCompactStore','ChainCompactStoreWords2752')
    swap(rim,'EndIntervalGrid','EndIntervalOnly',['28','34'])
    swap(rim,'EndExact78','EndExact78Share2752')
    swap(rim+'ScaleAdaptive','Support','Compact','900 500 501 502 503 511 512 513 523'.split())
    swap(low,'Vector','SixRow')
    swap(low,'DigitTest','DigitCore')
    swap(u+'ChainCompact','Rows','Bits','012345')
    swap(rim+'Reduced','Stripe','Packed','012345')
    swap(rim+'Reduced','Stripe','Totals','Early0 Late0 Late1 Late2 Late3 Saved'.split())
    swap('Alias29','Cost','Diff','01234567')
    swap('Alias29ContactsPairGather','Pool','Quad',[a+b for a in '012345' for b in '0123456'])
    swap(u+'Small','Plane','Built','012345')
    swap(u+'Small','Q','V',map(str,range(1,29)))
    swap(u+'Small','Base','Seed')
    swing='InteriorPacked OverlapUnits OverlapLeft OverlapRight ExceptionTable DepleteWholeTable FutureTable DepleteTable InteriorWidth'
    swap(u+'Outside','Triple','Stored',swing.split())
    swap(u+'ChainRim','Hist','Bins',[m.split('ChainRimHist')[1] for m in rows if m.startswith(u+'ChainRimHistU') and rows[m]['origin']!='src'])
    swap(rim+'EndReduced','Pages','Sheet','00 01 02 11 12 22'.split())
    swap(low+'Q6','Half','S3')
    swap(low+'Q6','Check','S6')
    swap(low+'Q6','M6','S6')
    swap(u+'HighSource','Rolling','Encoded',['Book','SparseBook','Archive'])
    swap(u+'ChainCompactStore','Root','Seed')
    swap(rim+'End','Data','Seed')
    swap(rim+'EndInterval','Output','Result')
    swap(u+'PairedHigh','Kernel','Direct')
    swap(u+'PairedHigh','Run','Gen')
    swap(u+'PairedHigh','MediumRun','MediumGen')
    swap(u+'ChainWarmProofMini','Late','Grid')
    swap('Alias29','PortPairTab','PortPairNew')
    swap('Alias29','SearchCost','SearchRows')
    scale=rim+'Scale'
    for name in ('EarlyBank','StreamBank','ReducedJobs01','ReducedJobs02','ReducedJobs03',
                 'AdaptiveJobs11','AdaptiveJobs12','AdaptiveJobs13','AdaptiveJobs23'):
        pairs[scale+name]=scale+'JobInterface2752'
    pairs.update({scale+'Bank'+h:scale+'BankInterface2752' for h in '9753'})
    changes=[]
    final={}
    todo=list(ROOTS)
    with subprocess.Popen(['git','cat-file','--batch'],stdin=subprocess.PIPE,stdout=subprocess.PIPE) as cat:
        while todo:
            m=todo.pop()
            if m in final:
                continue
            if m in rows:
                r=rows[m]
            else:
                ref=F2 if m in extra else RECENT
                cat.stdin.write((ref+':src/'+m+'.lean\n').encode())
                cat.stdin.flush()
                meta=cat.stdout.readline().split()
                if len(meta)!=3:
                    raise ValueError((m,ref))
                data=cat.stdout.read(int(meta[2]))
                assert cat.stdout.read(1)==b'\n'
                if m in extra:
                    assert len(data)==extra[m]
                deps=[d for d in re.findall(r'^import (\S+)',data.decode(),re.M) if d.split('.')[0] not in EXTERNAL]
                r=dict(origin='src',imports=' '.join(deps),bytes=len(data))
            deps=[]
            size=r['bytes']
            for d in r['imports'].split():
                new=pairs.get(d,d)
                if new!=d:
                    delta=len(new)-len(d)
                    changes.append((m,d,new,delta))
                    size+=delta
                deps.append(new)
            final[m]=dict(r,bytes=size,imports=' '.join(deps))
            todo.extend(deps)
        cat.stdin.close()
    order=set(TopologicalSorter({m:r['imports'].split() for m,r in final.items()}).static_order())
    assert order==set(final)
    assert not set(pairs).intersection(order)
    remaining=sorted(((-r['bytes'],m,r['origin']) for m,r in final.items() if r['origin']!='src'))
    size=sum(r['bytes'] for r in final.values())
    private=-sum(x for x,m,k in remaining)
    print('extended',len(final),'removed',len(after-order),'added',len(order-after),'edges',len(changes))
    print('extended saving',total-size,'left',size,'private',len(remaining),private,'gap',size-CAP)
    print('inactive redirects',sorted(set(pairs)-{old for _,old,_,_ in changes}))
    (out/'remaining.tsv').write_text('module\tbytes\torigin\n'+''.join(f'{m}\t{-x}\t{k}\n' for x,m,k in remaining))
    (out/'redirects.tsv').write_text('caller\told\tnew\tdelta\n'+''.join(f'{m}\t{d}\t{n}\t{x}\n' for m,d,n,x in sorted(changes)))
    (out/'sizes.tsv').write_text('module\tbytes\torigin\n'+''.join(f"{m}\t{r['bytes']}\t{r['origin']}\n" for m,r in sorted(final.items())))


def stage_projection(rows,seen,total,width,out):
    """Budget the next substitutions by module name. Charge full replacement text."""
    rim='Uniform2754RimArithmetic'
    profiles=['Uniform2754PairedLowProfile'+q+'B'+b+t for q in ('17','28') for b in '79'
              for t in (('','OK') if q=='17' else ('','OK','H0','H2','H4'))]
    values=[rim+s for s in ('DefCenter','EndLastValues','EndLagValues','DefOneValues',
            'DefDoubleValues','DefShutSideValues','DefShutTargetValues')]
    banks=[rim+s for s in ('DefAB','DefCompress','DefDoubleBank','DefOneBank','EndLag',
           'DefShutSideBank','DefShutTargetBank','DefReducedAtoms')]
    overlay=rows.copy()
    for label,modules in [('profile',profiles),('values',values),('banks',banks)]:
        assert set(modules)<=seen
        for m in modules+(['ShrinkProfile2752','ShrinkExactRows2752'] if label=='profile' else []):
            path=m+('Closed2752' if m in modules else '')
            text=git('show',SCALE+':src/'+path+'.lean')
            deps=[d.removesuffix('Closed2752') for d in re.findall(r'^import (\S+)',text,re.M)
                  if d.split('.')[0] not in EXTERNAL]
            overlay[m]=dict(origin='src',bytes=len(text.encode()),imports=' '.join(deps))
        order=set(TopologicalSorter({m:r['imports'].split() for m,r in overlay.items()}).static_order())
        assert order==set(overlay)
        after,extra=projection(overlay)
        assert set(modules)<=after
        size=sum(r['bytes'] for m,r in overlay.items() if m in after)+sum(extra.values())
        private=sum(r['bytes'] for m,r in overlay.items() if m in after and r['origin']!='src')
        print(label,'replaced',len(modules),'pruned',len(seen-after),'added',len(after-seen),
              'net saving',total-size,'left',size,'private',private,'gap',size-CAP)
        seen,total=after,size
    if width is not None:
        width_projection(overlay,seen,total,width,out)


def scale_projection(rows,base,seen,projected,width,out):
    """Count exact import edits on top of the F2 projection, including private callers."""
    prefix='Uniform2754RimArithmeticScale'
    redirects={prefix+'Bank'+h:prefix+'BankInterface2752' for h in '9753'}
    for name in ('EarlyBank','StreamBank','ReducedJobs01','ReducedJobs02','ReducedJobs03',
                 'AdaptiveJobs11','AdaptiveJobs12','AdaptiveJobs13','AdaptiveJobs23'):
        redirects[prefix+name]=prefix+'JobInterface2752'
    updated=rows.copy()
    delta=edges=callers=0
    for m,r in rows.items():
        deps=r['imports'].split()
        old=[d for d in deps if d in redirects]
        if not old:
            continue
        assert m in seen
        if r['origin']=='src':
            data=git('show',BASE+':src/'+m+'.lean').encode()
        else:
            data=(base/r['origin']/(m+'.lean')).read_bytes()
        assert hashlib.sha256(data).hexdigest()==r['sha256']
        changed=data
        inserted=set()
        for d in old:
            target=redirects[d]
            line=('import '+d+'\n').encode()
            assert data.count(line)==1
            changed=changed.replace(line,b'' if target in inserted else
                                    ('import '+target+'\n').encode())
            inserted.add(target)
        delta+=len(changed)-len(data)
        edges+=len(old)
        callers+=1
        updated[m]=dict(r,bytes=len(changed),imports=' '.join([d for d in deps if d not in old]+sorted(inserted)))
    assert (callers,edges)==(21,24)
    for suffix in ('BankInterface2752','JobInterface2752','BanksClosed2752','JobsClosed2752'):
        m=prefix+suffix
        assert m not in rows
        text=git('show',SCALE+':src/'+m+'.lean')
        updated[m]=dict(origin='src',bytes=len(text.encode()),imports=' '.join(re.findall(
            r'^import (\S+)',text,re.M)))
    list(TopologicalSorter({m:r['imports'].split() for m,r in updated.items()}).static_order())
    after,extra=projection(updated)
    assert seen-after==set(redirects) and after-seen==updated.keys()-rows.keys()
    total=sum(r['bytes'] for m,r in updated.items() if m in after)+sum(extra.values())
    private=sum(r['bytes'] for m,r in updated.items() if m in after and r['origin']!='src')
    print('scale redirects',edges,'callers',callers,'import delta',delta,'net saving',projected-total)
    print('F2 and scale',len(after),total,'private left',private,'gap',total-CAP)
    stage_projection(updated,after,total,width,out)


def report(rows,base,out,width):
    seen,added=projection(rows)
    if OLD in seen or NEW not in seen:
        raise ValueError("producer was not redirected")
    table=[]
    for m,r in rows.items():
        if r['origin']=='src':
            continue
        copy=base/'excluded-src'/(m+'.lean')
        if hashlib.sha256(copy.read_bytes()).hexdigest()!=r['sha256']:
            raise ValueError('different excluded copy: '+m)
        status,family,reason=classify(m,m not in seen)
        table.append(dict(module=m,bytes=r['bytes'],roots=r['roots'],classification=status,
                          family=family,reason=reason,origin=r['origin'],sha256=r['sha256']))
    table.sort(key=lambda r:(-r['bytes'],r['module']))
    out.mkdir()
    tracked_table(rows,out)
    with (out/'excluded.tsv').open('x') as f:
        w=csv.DictWriter(f,fieldnames=list(table[0]),delimiter='\t',lineterminator='\n')
        w.writeheader()
        w.writerows(table)
    totals=Counter()
    counts=Counter()
    for r in table:
        for key in [(r['classification'],'all'),(r['classification'],r['family'])]:
            totals[key]+=r['bytes']
            counts[key]+=1
    with (out/'families.tsv').open('x') as f:
        w=csv.writer(f,delimiter='\t',lineterminator='\n')
        w.writerow(['classification','family','modules','bytes'])
        for k in sorted(totals,key=lambda k:(-totals[k],k)):
            w.writerow([*k,counts[k],totals[k]])
    whole=sum(r['bytes'] for r in rows.values())
    private=sum(r['bytes'] for r in table)
    kept=sum(r['bytes'] for r in table if r['module'] in seen)
    new=sum(added.values())
    for label in ('replaced by F2','same method','different method'):
        print(label,counts[label,'all'],totals[label,'all'])
    projected=sum(r['bytes'] for m,r in rows.items() if m in seen)+new
    print('original',len(rows),whole,'private',len(table),private)
    print('original tracked',len(rows)-len(table),whole-private,'gap',whole-private-CAP)
    for k in (10, 50, 100, 250):
        print('tracked top',k,sum(sorted((r['bytes'] for r in rows.values()
                                        if r['origin']=='src'),reverse=True)[:k]))
    print('added',len(added),new,'private left',kept,'gap',kept-CAP)
    print('projected',len(seen),projected,'gap',projected-CAP)
    scale_projection(rows,base,seen,projected,width,out)
    for path in sorted(out.glob('*.tsv')):
        print(path.name,hashlib.sha256(path.read_bytes()).hexdigest())


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('base',type=Path,help='parent of the private source directories')
    p.add_argument('out',type=Path)
    p.add_argument('--width',type=Path,help='full ShrinkRunWidth2752 tree')
    args=p.parse_args()
    report(inventory(args.base),args.base,args.out,args.width)
